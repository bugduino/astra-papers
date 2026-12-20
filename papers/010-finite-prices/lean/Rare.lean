import Leaves
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I X Y C : Type} [Fintype I] [Fintype Y] [Fintype C]
  {K : Space I} {k ell g R h d : ℕ}

def ntrue {D : Type} [Fintype D] (P : D → Prop) : ℝ :=
  ∑ i, if P i then 1 else 0

lemma ntrue_card {D : Type} [Fintype D] (P : D → Prop) :
    ntrue P = ((univ.filter P).card : ℝ) := by
  simp [ntrue,← sum_filter]

lemma ntrue_product {D E : Type} [Fintype D] [Fintype E] (P : D × E → Prop) :
    ntrue P = ∑ x, ntrue fun y => P (x,y) := Fintype.sum_prod_type _

lemma ntrue_union {D : Type} [Fintype D] {P A B : D → Prop}
    (h : ∀ i, P i → A i ∨ B i) : ntrue P ≤ ntrue A + ntrue B := by
  unfold ntrue
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by specialize h i; split_ifs at * <;> norm_num <;> tauto

lemma ntrue_le {D : Type} [Fintype D] {P A : D → Prop}
    (h : ∀ i, P i → A i) : ntrue P ≤ ntrue A := by
  rw [ntrue_card,ntrue_card]
  exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr
    ⟨mem_univ _,h i (mem_filter.mp hi).2⟩)

/-- Count successful outcomes with fixed external randomness.
Every terminal cell has a common tape. Its dependent continuation sets
can shrink arbitrarily, but no surviving output slope may be omitted. -/
theorem rare (far : Apart K h) (rob : Robust K g ell R h) (cost : ell * R ≤ g)
    (hn : 0 < g) (p : 0 < ell) (size : h ≤ Fintype.card I)
    (word : Y → V I) (inj : Function.Injective word)
    (l : Tape I X) (ord : Ordered l) (budget : l.length ≤ k)
    (f : X → V I) (wf : Wire l f)
    (pack : (Fin d → I) → Y → C)
    (leaf : (Fin d → I) → C → Set X)
    (path : ∀ y, ∃ S, Safe S K l ∧
      Path l d S (fun a => leaf a (pack a y)))
    (ok : (Fin d → I) × Y → Prop)
    (fits : ∀ a y, ok (a,y) → ∃ x ∈ leaf a (pack a y), f x = word y) :
    ntrue ok ≤ (Fintype.card I : ℝ)^d * (Fintype.card C * (2:ℝ)^g) +
      (Fintype.card Y : ℝ) * (2^(k/ell) * (Fintype.card I - (h:ℝ)/2)^d) := by
  let L (a : Fin d → I) (y : Y) := count (leaf a (pack a y)) l
  let light (z : (Fin d → I) × Y) := ok z ∧ L z.1 z.2 < g
  let full (z : (Fin d → I) × Y) := g ≤ L z.1 z.2
  refine (ntrue_union (A:=light) (B:=full)
    (fun z hz => (lt_or_ge (L z.1 z.2) g).imp (fun u => ⟨hz,u⟩) id)).trans (add_le_add ?_ ?_)
  · rw [ntrue_product]
    calc
      _ ≤ ∑ _a : Fin d → I, (Fintype.card C : ℝ)*2^g := by
        apply sum_le_sum
        intro a _
        rw [ntrue_card]
        have z := light_count word inj (fun _ => l) (fun _ => f)
          (fun _ => ord) (fun _ => wf) (pack a) (leaf a) g (fun y => ok (a,y)) (fits a)
        have e := Nat.cast_le (α:=ℝ) |>.mpr z
        convert e using 1
        · congr 2
          ext v
          simp [light,L]
        · push_cast
          rfl
      _ = _ := by simp [Fintype.card_fun]
  · rw [ntrue_product]
    unfold ntrue
    rw [sum_comm]
    calc
      _ ≤ ∑ _y : Y, (2:ℝ)^(k/ell) * (Fintype.card I - (h:ℝ)/2)^d := by
        apply sum_le_sum
        intro y _
        obtain ⟨S,hs,hp⟩ := path y
        have z := heavy_bound ord far rob cost hn p size hs
          (Credit.initial _ _ _ _ ((count_le _ _).trans budget)) hp
        simpa [heavy,L,full] using z
      _ = _ := by simp

end
end Astra.Finite
