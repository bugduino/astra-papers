import Study009

/-! A reader's version of the lower bound. Use the maximum of the
list of actual products divided by their sum. State the circuit
quantifier before the approximation factor, and use no log prices. -/

namespace Review
noncomputable section
open Classical Finset Astra Astra.CNF
variable {n : ℕ}

def productAt (w X : Fin n → ℝ) :=
  ∏ i ∈ univ.filter (fun j => w j = 1), X i

def total (E : Finset (V (Fin n))) (X : V (Fin n)) :=
  ∑ w ∈ E, productAt w X

def share (E : Finset (V (Fin n))) (ne : E.Nonempty) (X : V (Fin n)) :=
  ((E.image (fun w => productAt w X)).max' (ne.image _)) / total E X

lemma product_eq (w X : V (Fin n)) : productAt w X = weight w X := by
  simp [productAt,prod_filter,weight]

lemma total_eq (E : Finset (V (Fin n))) : total E = partition E := by
  funext X
  simp [total,partition,product_eq]

lemma exact_share (E : Finset (V (Fin n))) (ne : E.Nonempty)
    {X : V (Fin n)} (hx : ∀ i, 0 < X i) {k : ℝ} (hk : 0 < k) :
    share E ne X = 1/k ↔ Share.AtShare E k X := by
  let f := fun w => productAt w X
  obtain ⟨w,hw,eq⟩ := mem_image.mp (max'_mem (E.image f) (ne.image _))
  have top (v) (hv : v ∈ E) : weight v X ≤ weight w X := by
    rw [← product_eq,← product_eq]
    exact (le_max' _ _ (mem_image_of_mem f hv)).trans_eq eq.symm
  have pos (v : V (Fin n)) : 0 < productAt v X := prod_pos fun i _ => hx i
  have ht : 0 < total E X := sum_pos (fun v _ => pos v) ne
  unfold share
  rw [← eq,div_eq_div_iff ht.ne' hk.ne',one_mul,total_eq]
  change productAt w X * k = _ ↔ _
  rw [product_eq,mul_comm]
  constructor
  · exact fun he => ⟨hx,w,hw,top,he.symm⟩
  · rintro ⟨_,v,hv,maxv,he⟩
    rw [he,le_antisymm (top v hv) (maxv w hw)]

theorem result (ε : ℝ) (eps : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let E := flagged L
      let domain := fun X => (∀ i, 0 < X i) ∧
        share E (Study.flagged_inhabited L) X = 1/(2:ℝ)^(3*L)
      (∃ X, domain X) ∧
      ∀ q B g, Positive _ q B → g ∈ B → ∀ K : ℝ, 1 ≤ K →
        (∀ X, domain X → total E X / K ≤ g X ∧ g X ≤ K * total E X) →
        (5*((L/3:ℕ):ℝ)+1)^(4/(1 + Real.log 5 / Real.log 2)-ε) ≤ q := by
  obtain ⟨L₀,hL₀⟩ := Share.exponential ε eps
  refine ⟨L₀,fun L hL => ?_⟩
  obtain ⟨⟨X,hx⟩,bound⟩ := hL₀ L hL
  have ne := Study.flagged_inhabited L
  have hk : 0 < (2:ℝ)^(3*L) := by positivity
  refine ⟨⟨X,hx.1,(exact_share _ ne hx.1 hk).mpr hx⟩,fun q B g p hg K hK ok => ?_⟩
  rw [← Study.alpha_identity]
  apply bound q B g p hg
  refine ⟨K,hK,fun Y hy => ?_⟩
  rw [← total_eq]
  exact ok Y ⟨hy.1,(exact_share _ ne hy.1 hk).mpr hy⟩

#print axioms result
end
end Review
