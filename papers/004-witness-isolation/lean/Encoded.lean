import Syntax
import SolverCost
namespace Iso.Description
noncomputable section

/-! Common length binary descriptions. One parameter bit per literal slot,
one one-hot block per instruction (including unused rows), one output selector.
The same isolator must handle all syntaxes of a given shape. -/
variable {P I : Type} {L : ℕ}

abbrev Bits (P I : Type) (L : ℕ) :=
  P ⊕ Ref P I L ⊕ (Fin L × Option (Inst P I L))

def encode (g : Program P I L) (x : V P) : V (Bits P I L) := by
  classical
  exact Sum.elim x (Sum.elim (fun a => decide (g.out = a))
    (fun ij => decide (g.gates[ij.1.val]? = ij.2)))

theorem faithful {g h : Program P I L} {x y : V P} (he : encode g x = encode h y) :
    g = h ∧ x = y := by
  classical
  have hx : x = y := funext fun i => congrFun he (.inl i)
  have ho : g.out = h.out := by
    simpa [encode] using congrFun he (.inr (.inl h.out))
  have hg : g.gates = h.gates := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < L
    · simpa [encode] using congrFun he (.inr (.inr (⟨j,hj⟩,h.gates[j]?)))
    · rw [List.getElem?_eq_none (g.bound.trans (not_lt.mp hj)),
        List.getElem?_eq_none (h.bound.trans (not_lt.mp hj))]
  cases g; cases h
  simp_all

def refs (n : ℕ) := 2+(n+(n+n))
def room (n : ℕ) := n+(refs n+n*(refs n*(refs n*16)+1))

theorem poly_room : Poly room := by
  let i := Poly.input
  have r : Poly refs := (Poly.const 2).plus (i.plus (i.plus i))
  exact i.plus (r.plus (i.times ((r.times (r.times (Poly.const 16))).plus (Poly.const 1))))

theorem room_bound [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
    (hp : Fintype.card P ≤ L) (hi : Fintype.card I ≤ L) :
    Fintype.card (Bits P I L) ≤ room L := by
  have hr : Fintype.card (Ref P I L) ≤ refs L := by
    simp only [Ref,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,refs]
    omega
  simp only [Bits,Inst,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option,Fintype.card_bool,Fintype.card_fin,room] at *
  exact Nat.add_le_add hp (Nat.add_le_add hr (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul hr (Nat.mul_le_mul hr le_rfl)) 1)))

/-- The probability quantifier ranges over all nonempty affine solution
sets of all circuit descriptions. There is no input containing a basis.
The row count is a polynomial output capacity, with unused rows 0=0. -/
def Isolator (C : ℝ) : Prop :=
  ∃ (p : ℕ → ℕ) (n₀ : ℕ), Poly p ∧
  ∀ (P I : Type) [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I] (L : ℕ),
    n₀ ≤ Fintype.card I →
    ∃ (s r : ℕ) (a : V (Bits P I L) × V (Fin s) → Fin r → Row I),
      s ≤ p (Fintype.card (Bits P I L)) ∧ r ≤ p (Fintype.card (Bits P I L)) ∧
      Net (reads (Bits P I L) (Fin s)) (p (Fintype.card (Bits P I L))) (outputBank a) ∧
      ∀ (g : Program P I L) (x : V P),
        (∃ z, solution (eval g) x z) → Flat (solution (eval g) x) →
        C / Fintype.card I ≤ (D.avg (V (Fin s))).E
          (fun u => bit (∃! z, solution (eval g) x z ∧ accepts (a (encode g x,u)) z))

theorem specialize {C : ℝ} (h : Isolator C) : Explicit C := by
  classical
  obtain ⟨p,n₀,hp,ha⟩ := h
  refine ⟨_, n₀, hp.comp poly_room,?_⟩
  intro P I _ _ _ L f hP hI hm hf
  obtain ⟨g,rfl⟩ := realize hf
  obtain ⟨s,r,a,hs,hr,hnet,hgood⟩ := ha P I L hm
  have hl := hp.mono (room_bound hP hI)
  let e (x : V P × V (Fin s)) := (encode g x.1,x.2)
  refine ⟨s,r,fun x => a (e x),hs.trans hl,hr.trans hl,?_,hgood g⟩
  have hi : ∀ w, reads (Bits P I L) (Fin s) w →
      freeWire (reads P (Fin s)) (fun x => w (e x)) := by
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · cases j with
      | inl i => exact .inl (.inl ⟨i,rfl⟩)
      | inr i => exact .inr ⟨encode g (origin P) (.inr i),rfl⟩
    · exact .inl (.inr ⟨j,rfl⟩)
  apply ((hnet.subst e hi).allow hl).out
  rintro _ ⟨ij,rfl⟩
  exact .inl ⟨_,⟨ij,rfl⟩,rfl⟩

end
end Iso.Description
