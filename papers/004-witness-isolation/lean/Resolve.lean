import Eliminate
namespace Iso
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {r : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem system_flat (rows : Fin r → Row I) : Flat (accepts rows) := by
  intro x y z hx hy hz i
  rw [(rows i).property,hx i,hy i,hz i]; rfl

namespace Ret

theorem step_spec {M : Ret I} {P : V I → Prop} (h : M.Spec P)
    (hf : Flat P) (r : Row I) : (M.step r).Spec (fun x => P x ∧ r.val x = false) := by
  let g := M.test r
  have eq (x : V I) : r.val (M.act x) = g.val x := rfl
  have good : (M.step r).ok = true ↔ M.ok = true ∧
      (g.val (origin I) = false ∨ g.val (pivot g) = false) := by simp [step,g]
  constructor
  · intro hm x
    obtain ⟨hok, hor⟩ := good.mp hm
    rw [step_act,fixPoint]
    cases hx : (M.test r).val x with
    | false => exact ⟨h.1 hok x,hx⟩
    | true =>
      change g.val x = true at hx
      have hn : g.val (pivot g) ≠ g.val (origin I) := by
        intro he
        have hh := pivot_spec g he x
        rw [he] at hor
        simp only [or_self] at hor
        rw [hor,hx] at hh
        contradiction
      refine ⟨hf (h.1 hok x) (h.1 hok (origin I)) (h.1 hok (pivot g)),?_⟩
      change r.val (tri (M.act x) (M.act (origin I)) (M.act (pivot g))) = false
      rw [r.property,eq,eq,eq,hx]
      cases ha : g.val (origin I) <;> cases hb : g.val (pivot g) <;> simp [ha,hb] at hn ⊢
  · rintro x ⟨hp,hx⟩
    obtain ⟨hok,hfix⟩ := h.2 x hp
    have hg : (M.test r).val x = false := by change r.val (M.act x) = _; rw [hfix,hx]
    constructor
    · apply good.mpr
      refine ⟨hok,?_⟩
      by_contra! hbad
      have h0 := Bool.eq_true_of_not_eq_false hbad.1
      have h1 := Bool.eq_true_of_not_eq_false hbad.2
      have h2 := pivot_spec g (h1.trans h0.symm) x
      exact Bool.false_ne_true (hg.symm.trans (h2.trans h0))
    · rw [step_act,fixPoint, hg]
      exact hfix

def solve : {r : ℕ} → (Fin r → Row I) → Ret I
  | 0, _ => initial I
  | _+1, a => (solve (fun j => a j.succ)).step (a 0)

theorem solve_spec (a : Fin r → Row I) : (solve a).Spec (accepts a) := by
  induction r with
  | zero =>
    have he : accepts a = fun _ => True := by funext x; simp [accepts]
    rw [he]; exact init_spec I
  | succ r ih =>
    let b (i : Fin r) := a i.succ
    have he : accepts a = fun x => accepts b x ∧ (a 0).val x = false := by
      funext x; simp [accepts,Fin.forall_fin_succ,b,and_comm]
    rw [he]; exact step_spec (ih b) (system_flat b) (a 0)

def unique (M : Ret I) : Bool :=
  M.ok && decide (∀ i j : I, M.act (basis i) j = M.act (origin I) j)

theorem is_unique {M : Ret I} {P : V I → Prop} (h : M.Spec P) :
    M.unique = true ↔ ∃! x, P x := by
  simp only [unique, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ho,hu⟩
    refine ⟨M.act (origin I),h.1 ho _,fun y hy => ?_⟩
    conv_lhs => rw [← (h.2 y hy).2]
    exact funext fun j => constant_on_basis (M.col j) (fun i => hu i j) y
  · rintro ⟨x,hx,hu⟩
    have ho := (h.2 x hx).1
    exact ⟨ho,fun i j => congrFun ((hu _ (h.1 ho (basis i))).trans (hu _ (h.1 ho (origin I))).symm) j⟩

def holds (M : Ret I) (x : V I) := M.ok = true ∧ M.act x = x

omit [Fintype I] [DecidableEq I] in
theorem holds_flat (M : Ret I) : Flat M.holds := by
  intro x y z hx hy hz
  exact ⟨hx.1,by rw [M.affine,hx.2,hy.2,hz.2]⟩

theorem solve_holds (a : Fin r → Row I) (x : V I) :
    (solve a).holds x ↔ accepts a x := by
  refine ⟨?_,(solve_spec a).2 x⟩
  rintro ⟨ho,he⟩
  exact he ▸ (solve_spec a).1 ho x

def code (M : Ret I) : Bool × (I → V (Option I)) :=
  (M.ok, fun i => coeff (M.col i))

theorem inject : Function.Injective (code (I:=I)) := by
  rintro ⟨b,f⟩ ⟨c,g⟩ h
  simp only [code, Prod.mk.injEq] at h
  exact congrArg₂ Ret.mk h.1 (funext fun i => row_ext fun j => congrFun (congrFun h.2 i) j)

instance : Fintype (Ret I) := Fintype.ofInjective code inject

theorem card (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Ret I) ≤ 2^(1+Fintype.card I*(Fintype.card I+1)) := by
  apply (Fintype.card_le_of_injective code inject).trans
  simp only [V,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
  rw [← pow_mul,Nat.mul_comm (Fintype.card I+1) (Fintype.card I),pow_add,pow_one]

end Ret
end
end Iso
