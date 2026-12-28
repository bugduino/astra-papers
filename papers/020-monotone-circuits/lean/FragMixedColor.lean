import FragSmall
import Mathlib.Data.Fintype.CardEmbedding

/-! Color coding for hitting disjoint pairs and singletons (Section 9).
The three class probabilities are 2/5, 1/5 and 2/5. Using 2K available
numbers lets us count injective labelings by K^a without Stirling. -/
noncomputable section
namespace Frag.Mixed
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {K j : ℕ}

abbrev Parts (V : Type*) := Finset (Finset V)
def verts (z : Parts V) := z.biUnion id

structure Valid (z : Parts V) : Prop where
  size : ∀ e ∈ z, e.card = 1 ∨ e.card = 2
  disj : (↑z : Set (Finset V)).PairwiseDisjoint id

variable {z D : Parts V}
omit [Fintype V] [DecidableEq V] in
lemma Valid.ne (h : Valid z) {e : Finset V} (he : e ∈ z) : e.Nonempty :=
  card_pos.mp (by rcases h.size e he with h|h <;> omega)

omit [Fintype V] [DecidableEq V] in
lemma Valid.sub (h : Valid z) (hd : D ⊆ z) : Valid D :=
  ⟨fun _ he => h.size _ (hd he),fun _ he _ hf hne => h.disj (hd he) (hd hf) hne⟩

omit [Fintype V] in
lemma Valid.card (h : Valid z) : (verts z).card = ∑ e ∈ z, e.card := card_biUnion h.disj

omit [Fintype V] [DecidableEq V] in
lemma Valid.unique (h : Valid z) {e d : Finset V} (he : e ∈ z) (hd : d ∈ z)
    {v : V} (hve : v ∈ e) (hvd : v ∈ d) : e = d := by
  by_contra hne
  exact disjoint_left.mp (h.disj he hd hne) hve hvd

abbrev Color (K : ℕ) := Option (Option (Fin (2*K)))

def prob (K : ℕ) : Color K → ℝ
  | none => 2/5
  | some none => 1/5
  | some (some _) => 1/(5*K)

lemma prob_nn (K : ℕ) (c : Color K) : 0 ≤ prob K c := by
  rcases c with _|(_|i) <;> simp only [prob] <;> positivity

lemma prob_sum (hk : 0 < K) : (∑ c, prob K c) = 1 := by
  simp [Fintype.sum_option,prob]
  field_simp
  ring

def law (K : ℕ) (χ : V → Color K) := ∏ v, prob K (χ v)

omit [DecidableEq V] in
lemma law_nn (K : ℕ) (χ : V → Color K) : 0 ≤ law K χ :=
  prod_nonneg fun _ _ => prob_nn K _

lemma law_sum (V : Type*) [Fintype V] [DecidableEq V] (hk : 0 < K) :
    (∑ χ : V → Color K, law K χ) = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun _ : V => prob K)]
  simp [prob_sum hk]

/-- Every part of z has a prescribed common color on its vertices. -/
def Fixed (z : Parts V) (c : Finset V → Color K) (χ : V → Color K) :=
  ∀ e ∈ z, ∀ v ∈ e, χ v = c e

lemma fixed_mass (hz : Valid z) (hk : 0 < K) (c : Finset V → Color K) :
    mass (law K) (Fixed z c) = ∏ e ∈ z, prob K (c e)^e.card := by
  let W (v : V) (u : Color K) := ∀ e ∈ z, v ∈ e → u = c e
  let w (v : V) (u : Color K) := if W v u then prob K u else 0
  have he (χ : V → Color K) : (if Fixed z c χ then law K χ else 0) = ∏ v, w v (χ v) := by
    by_cases h : Fixed z c χ
    · have h' (v : V) : W v (χ v) := fun e he hv => h e he v hv
      simp [w,h',h,law]
    · rw [if_neg h]
      unfold Fixed at h
      push_neg at h
      obtain ⟨e,he,v,hv,h'⟩ := h
      have hh : ¬ W v (χ v) := fun h => h' (h e he hv)
      exact (prod_eq_zero (mem_univ v) (by simp [w,hh])).symm
  have hout (v : V) (hv : v ∉ verts z) : (∑ u, w v u) = 1 := by
    have hh (u : Color K) : W v u :=
      fun e he hv' => (hv (mem_biUnion.mpr ⟨e,he,hv'⟩)).elim
    simp [w,hh,prob_sum hk]
  have hin (e : Finset V) (he : e ∈ z) (v : V) (hv : v ∈ e) :
      (∑ u, w v u) = prob K (c e) := by
    have hh (u : Color K) : W v u ↔ u = c e := by
      refine ⟨fun h => h e he hv,fun h d hd hvd => ?_⟩
      rw [hz.unique he hd hv hvd] at h
      exact h
    simp [w,hh]
  unfold mass
  simp_rw [he]
  rw [← Fintype.prod_sum w, ← prod_mul_prod_compl (verts z),
    prod_eq_one (fun v hv => hout v (mem_compl.mp hv)),mul_one]
  unfold verts
  rw [prod_biUnion hz.disj]
  refine prod_congr rfl fun e he => ?_
  rw [← prod_const]
  exact prod_congr rfl (hin e he)

def pairs (D : Parts V) := D.filter (fun e => e.card = 2)
abbrev Codes (K : ℕ) (D : Parts V) := ↥(pairs D) ↪ Fin (2*K)

def code (D : Parts V) (σ : Codes K D) (e : Finset V) : Color K :=
  if h : e ∈ pairs D then some (some (σ ⟨e,h⟩)) else if e ∈ D then some none else none

def Encoded (K : ℕ) (z D : Parts V) (χ : V → Color K) :=
  ∃ σ : Codes K D, Fixed z (code D σ) χ

omit [Fintype V] in
lemma code_unique (hz : Valid z) (hd : D ⊆ z) (χ : V → Color K) {σ τ : Codes K D}
    (hσ : Fixed z (code D σ) χ) (hτ : Fixed z (code D τ) χ) : σ = τ := by
  apply Function.Embedding.ext
  intro i
  have hi := hd (mem_filter.mp i.property).1
  obtain ⟨v,hv⟩ := hz.ne hi
  have hh := (hσ i.val hi v hv).symm.trans (hτ i.val hi v hv)
  simpa [code,i.property] using hh

lemma encoded_mass (hz : Valid z) (hd : D ⊆ z) (hk : 0 < K) :
    mass (law K) (Encoded K z D) = ∑ σ : Codes K D, ∏ e ∈ z, prob K (code D σ e)^e.card := by
  simp_rw [← fixed_mass hz hk]
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  by_cases hh : Encoded K z D χ
  · rw [if_pos hh]
    obtain ⟨σ,hσ⟩ := hh
    rw [sum_eq_single σ]
    · rw [if_pos hσ]
    · exact fun τ _ hne => if_neg (fun h => hne (code_unique hz hd χ h hσ))
    · simp
  · have hn (σ : Codes K D) : ¬ Fixed z (code D σ) χ := fun h => hh ⟨σ,h⟩
    simp [hh,hn]

end Frag.Mixed
