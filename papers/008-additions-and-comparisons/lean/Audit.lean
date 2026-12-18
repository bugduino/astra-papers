import Decision
import SAT
namespace Astra.Study
noncomputable section
open Classical Finset CNF
variable {N n : ℕ}

lemma ne_view {M : ℕ} (E : Finset (V (Fin N))) (ix : Fin M → Fin N)
    (ok : ∀ a : Bits M, side M a ↔ ∃ z ∈ E, z ∘ ix = word a) : E.Nonempty := by
  obtain ⟨x,hx⟩ := side_ok M
  obtain ⟨w,hw,_⟩ := (ok x).mp hx
  exact ⟨_,hw⟩

theorem inhabited (N : ℕ) : (words N).Nonempty :=
  ne_view (words N) (view N).ix (view N).exactView

theorem flagged_inhabited (N : ℕ) : (flagged N).Nonempty := by
  exact ⟨word (fun _ => false),mem_image.mpr
    ⟨_,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,rfl⟩⟩

/-- Conventional definitions in terms of occupied coordinates. -/
def occupied (w : V (Fin N)) := univ.filter (fun i => w i = 1)
def generating (E : Finset (V (Fin N))) (x : V (Fin N)) :=
  ∑ w ∈ E, ∏ i ∈ occupied w, x i
def score (w : V (Fin N)) (x : V (Fin N)) :=
  ∑ i ∈ occupied w, x i

theorem partition_eq (E : Finset (V (Fin N))) : partition E = generating E := by
  funext x
  simp only [partition,generating,occupied,prod_filter,weight]

theorem score_eq {E : Finset (V (Fin N))} (h : Binary E) {w} (hw : w ∈ E) (x) :
    score w x = form w x := by
  rw [score,occupied,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases h w hw i with he|he <;> simp [he]

def optimum (E : Finset (V (Fin N))) (ne : E.Nonempty) (x : V (Fin N)) :=
  (E.image (fun w => score w x)).max' (ne.image _)

theorem support_eq {E : Finset (V (Fin N))} (hb : Binary E) (ne : E.Nonempty)
    {f : Fn (Fin N)} : Supports E f ↔ f = optimum E ne := by
  constructor
  · intro hs
    funext x
    obtain ⟨hu,w,hw,he⟩ := hs x
    apply le_antisymm
    · rw [← he,← score_eq hb hw]
      exact le_max' _ _ (mem_image_of_mem (fun w => score w x) hw)
    · unfold optimum
      apply max'_le
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      rw [score_eq hb hv]
      exact hu v hv
  · rintro rfl x
    constructor
    · intro w hw
      rw [← score_eq hb hw]
      exact le_max' _ _ (mem_image_of_mem (fun w => score w x) hw)
    · obtain ⟨w,hw,he⟩ := mem_image.mp (max'_mem (E.image (fun w => score w x)) (ne.image _))
      exact ⟨_,hw,(score_eq hb hw x).symm.trans he⟩

theorem exact_signed (h : Scales.threshold ≤ N) {A : Set (Fn (Fin N))}
    (hc : Signed (Fin N) n A) (ho : optimum (words N) (inhabited N) ∈ A) :
    N^4 ≤ (2^103 * n * (Nat.log 2 N)^3)^3 :=
  signed_bound (K:=0) (a:=optimum (words N) (inhabited N)) h hc ho ((support_eq (binary N) (inhabited N)).mpr rfl) (by simp)

theorem exact_encoded_sat (ε : ℝ) (hε : 0 < ε) :
    ∃ B, ∀ L ≥ B, ∀ (n : ℕ) (A : Set (Fn (Fin (5*L+1)))),
      Signed _ n A → optimum (flagged L) (flagged_inhabited L) ∈ A →
      (5*(L:ℝ)+1)^(Rate.alpha-ε) ≤ n := by
  obtain ⟨B,hB⟩ := encoded_sat ε hε
  refine ⟨B,fun L hL n A hc ho => ?_⟩
  obtain ⟨g,hg,_,hs⟩ := hB L hL
  exact hg.trans (Nat.cast_le.mpr (hs _ _ _ (optimum (flagged L) (flagged_inhabited L)) 0 hc ho
    ((support_eq (binary_flagged L) (flagged_inhabited L)).mpr rfl) (by simp)))

set_option exponentiation.threshold 512 in
theorem alpha_lower : (301:ℝ)/250 < Rate.alpha := by
  have hh : (100:ℝ)^301 < 256^250 := by norm_num
  have hl := Real.log_lt_log (by positivity) hh
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [Rate.alpha,lt_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

#print axioms support_eq
#print axioms partition_eq
#print axioms exact_signed
#print axioms exact_encoded_sat
#print axioms alpha_lower
end
end Astra.Study
