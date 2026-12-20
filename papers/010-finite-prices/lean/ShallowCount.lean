import Shallow
import Realized
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I X C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
    {S : Set X} {K : Space I} {l : Tape I X} {h d n : ℕ} {f : X → V I}

theorem shallow_tail (far : Apart K h) (size : h ≤ Fintype.card I)
    (p : Height l n f) (safe : Safe S K l) {leaf} (path : Path l d S leaf) :
    ∑ a, bit f (leaf a) ≤ 2^(3*n) * (Fintype.card I - (h:ℝ)/2)^d := by
  obtain ⟨W,lo,hi,step⟩ := potential far p
  let c : ℝ := Fintype.card I - (h:ℝ)/2
  have cp : 0 ≤ c := by
    have le : (h:ℝ) ≤ Fintype.card I := by exact_mod_cast size
    unfold c
    linarith [Nat.cast_nonneg (α:=ℝ) h]
  have upper : W S ≤ 2^(3*n) := by rw [pow_mul]; norm_num; exact hi S
  refine le_trans ?_ (mul_le_mul_of_nonneg_right upper (pow_nonneg cp d))
  induction d generalizing S with
  | zero =>
    rw [pow_zero,mul_one,Fintype.sum_unique]
    unfold bit
    split
    · have h := lo S
      rwa [bit,if_pos (Varies.up ‹_› (path _))] at h
    · exact (bit_pos _ _).trans (lo S)
  | succ d ih =>
    unfold Path at path
    choose T sub st recu using path
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => I)),Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, W (T i)*c^d := by
        exact sum_le_sum fun i _ => ih (safe.restrict (sub i)) (recu i)
          (by rw [pow_mul]; norm_num; exact hi _)
      _ ≤ _ := by
        rw [← sum_mul,pow_succ',← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg cp d)
        linarith [step S safe T sub st,
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (bit_pos f S)]

theorem shallow_rare (far : Apart K h) (size : h ≤ Fintype.card I)
    (word : Y → V I) (inj : Function.Injective word)
    (p : Height l n f)
    (pack : (Fin d → I) → Y → C)
    (leaf : (Fin d → I) → C → Set X)
    (path : ∀ y, ∃ S, Safe S K l ∧
      Path l d S (fun a => leaf a (pack a y)))
    (ok : (Fin d → I) × Y → Prop)
    (fits : ∀ a y, ok (a,y) → ∃ x ∈ leaf a (pack a y), f x = word y) :
    ntrue ok ≤ (Fintype.card I : ℝ)^d * Fintype.card C +
      (Fintype.card Y : ℝ) * (2^(3*n) * (Fintype.card I - (h:ℝ)/2)^d) := by
  let full (z : (Fin d → I) × Y) := Varies f (leaf z.1 (pack z.1 z.2))
  let light (z) := ok z ∧ ¬full z
  refine (ntrue_union (A:=light) (B:=full)
    (fun z hz => or_iff_not_imp_right.mpr fun h => ⟨hz,h⟩)).trans (add_le_add ?_ ?_)
  · rw [ntrue_product]
    calc
      _ ≤ ∑ _a : Fin d → I, (Fintype.card C : ℝ) := by
        apply sum_le_sum
        intro a _
        rw [ntrue_card]
        apply Nat.cast_le.mpr
        let A := univ.filter fun y => light (a,y)
        have hi : Set.InjOn (pack a) (↑A) := by
          intro v hv w hw eq
          obtain ⟨x,hx,e⟩ := fits a v (mem_filter.mp hv).2.1
          obtain ⟨z,hz,r⟩ := fits a w (mem_filter.mp hw).2.1
          rw [← eq] at hz
          by_contra ne
          exact (mem_filter.mp hv).2.2 ⟨x,hx,z,hz,fun t => ne (inj (e.symm.trans (t.trans r)))⟩
        convert (card_image_of_injOn hi).ge.trans (card_le_univ _) using 2
        ext y; simp [A]
      _ = _ := by simp [Fintype.card_fun]
  · rw [ntrue_product]
    unfold ntrue
    rw [sum_comm]
    calc
      _ ≤ ∑ _y : Y, (2:ℝ)^(3*n) * (Fintype.card I - (h:ℝ)/2)^d := by
        apply sum_le_sum
        intro y _
        obtain ⟨S,hS,t⟩ := path y
        exact shallow_tail far size p hS t
      _ = _ := by simp

end
end Astra.Finite
