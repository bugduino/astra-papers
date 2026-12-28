import Matching
import FragMixedMin
import EdgeKernel

/-! Counting edges when a set of vertices is fixed. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag Frag.Mixed Edges
open scoped Classical
variable {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype X]
  {G : Graph V E} {t : ℕ} {D : Finset V} {r : ℝ} {μ : X → ℝ} {row : X → Finset E}

def interior (G : Graph V E) (D : Finset V) := univ.filter fun e => G.ends e ⊆ D
def vertices (G : Graph V E) (C : Finset E) := C.biUnion G.ends

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma card_vertices (G : Graph V E) (C : Finset E) :
    (vertices G C).card ≤ 2*C.card := by
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun e _ => (G.pair e).le

omit [Fintype V] [DecidableEq E] in
lemma card_interior (G : Graph V E) (D : Finset V) :
    (interior G D).card ≤ D.card^2 := by
  rw [pow_two,← card_product]
  have hex (e : E) : ∃ a : V × V, G.ends e = {a.1,a.2} := by
    obtain ⟨a,b,_,he⟩ := card_eq_two.mp (G.pair e)
    exact ⟨(a,b),he⟩
  choose f hf using hex
  refine card_le_card_of_injOn f (fun e he => ?_) (fun i _ j _ h => G.simple ?_)
  · have hh := (mem_filter.mp he).2
    rw [hf] at hh
    exact mem_product.mpr ⟨hh (by simp),hh (by simp)⟩
  · rw [hf,hf,h]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma partner (G : Graph V E) (e : E) (v : V) (hv : v ∈ G.ends e) :
    ∃ w ∈ G.ends e, w ≠ v ∧ G.ends e = {v,w} := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (G.pair e)
  rw [he] at hv ⊢
  rcases mem_insert.mp hv with rfl | hv
  · exact ⟨b,by simp,Ne.symm hab,rfl⟩
  · rw [mem_singleton.mp hv]
    exact ⟨a,by simp,hab,by rw [pair_comm]⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma assigned_count (G : Graph V E) (S : Finset E) (v : V) (D : Finset V)
    (h : ∀ e ∈ S, ∃ w ∈ D, G.ends e = {v,w}) : S.card ≤ D.card := by
  choose w hw using (show ∀ e : ↥S, ∃ w ∈ D, G.ends e.val = {v,w} from fun e => h _ e.property)
  rw [← card_attach]
  refine card_le_card_of_injOn w (fun e _ => (hw e).1) ?_
  intro e _ e' _ he
  exact Subtype.ext (G.simple (by rw [(hw e).2,(hw e').2,he]))

def trim (G : Graph V E) (D : Finset V) (e : E) := G.ends e \ D
def pre (G : Graph V E) (D T : Finset V) := univ.filter fun e => trim G D e = T

omit [Fintype V] [DecidableEq E] in
lemma trim_count (G : Graph V E) (ht : D.card ≤ t) (T : Finset V)
    (hs : T.card = 1 ∨ T.card = 2) :
    (pre G D T).card ≤ if T.card = 2 then 1 else t := by
  rcases hs with hs|hs
  · obtain ⟨v,rfl⟩ := card_eq_one.mp hs
    rw [if_neg (by simp)]
    refine (assigned_count G _ v D ?_).trans ht
    intro e he
    have hh := (mem_filter.mp he).2
    obtain ⟨w,hw,hne,hew⟩ := partner G e v (mem_sdiff.mp
      (show v ∈ trim G D e by rw [hh]; simp)).1
    refine ⟨w,?_,hew⟩
    by_contra hn
    have hw' : w ∈ trim G D e := mem_sdiff.mpr ⟨hw,hn⟩
    exact hne (mem_singleton.mp (hh ▸ hw' : w ∈ ({v} : Finset V)))
  · rw [if_pos hs]
    have h (e) (he : e ∈ pre G D T) : T = G.ends e :=
      eq_of_subset_of_card_le (by rw [← (mem_filter.mp he).2]; exact sdiff_subset)
        (by rw [hs,G.pair])
    exact card_le_one.mpr fun e he f hf => G.simple ((h e he).symm.trans (h f hf))

omit [Fintype V] [DecidableEq E] in
lemma price_bound (G : Graph V E) (hr : 0 < r) (ht : D.card ≤ t)
    (T : Finset V) (hs : T.card = 1 ∨ T.card = 2) :
    ((pre G D T).card:ℝ) * r⁻¹ ≤ price r (r/t) T := by
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (trim_count G ht T hs)) (inv_nonneg.mpr hr.le)
  unfold price
  split_ifs with h
  · simpa [h] using hh
  · simpa [h,inv_div,div_eq_mul_inv] using hh

omit [Fintype V] in
lemma trim_mass (G : Graph V E) (hr : 0 < r) (ht : D.card ≤ t)
    (hc : Cap r μ row) (U : Parts V) (hu : Valid U) (C : Finset E)
    (hd : ∀ e ∈ C, trim G D e ∉ U) :
    mass μ (fun x => C ⊆ row x ∧ U ⊆ (row x).image (trim G D)) ≤
      (r^C.card)⁻¹ * ∏ T ∈ U, price r (r/t) T := by
  induction U using Finset.induction_on generalizing C with
  | empty => simpa using cap_mass hc C
  | @insert T U hT ih =>
    let g (e : E) (x : X) := insert e C ⊆ row x ∧ U ⊆ (row x).image (trim G D)
    let w := ∏ S ∈ U, price r (r/t) S
    have hu' := hu.sub (subset_insert T U)
    have h1 (e) (he : e ∈ pre G D T) :
        mass μ (g e) ≤ (r^(C.card+1))⁻¹ * w := by
      have hh := (mem_filter.mp he).2
      have hne : e ∉ C := fun h => hd e h (by rw [hh]; simp)
      rw [← card_insert_of_not_mem hne]
      refine ih hu' (insert e C) ?_
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [hh]
      · exact fun h => hd _ hi (mem_insert_of_mem h)
    have h2 := mass_cover hc.nn (pre G D T) g
      (P := fun x => C ⊆ row x ∧ insert T U ⊆ (row x).image (trim G D)) (by
        intro x _ h
        obtain ⟨he,hs⟩ := insert_subset_iff.mp h.2
        obtain ⟨e,he,h'⟩ := mem_image.mp he
        exact ⟨e,mem_filter.mpr ⟨mem_univ _,h'⟩,insert_subset he h.1,hs⟩)
    have hh := h2.trans (sum_le_sum h1)
    rw [sum_const,nsmul_eq_mul,pow_succ,mul_inv] at hh
    refine hh.trans ?_
    rw [prod_insert hT]
    have hn : 0 ≤ w := prod_nonneg fun i _ => by unfold price; split <;> positivity
    calc
      _ = (r^C.card)⁻¹ * ((((pre G D T).card:ℝ)*r⁻¹)*w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (price_bound G hr ht T (hu.size _ (mem_insert_self _ _))) hn) (by positivity)

omit [Fintype V] [DecidableEq E] in
lemma trim_valid {C : Finset E} (h : DisjointEdges G C) (hD : Disjoint C (interior G D)) :
    Valid (C.image (trim G D)) := by
  constructor
  · intro T hT
    obtain ⟨e,he,rfl⟩ := mem_image.mp hT
    have hh : 0 < (trim G D e).card := by
      have ha : ¬ G.ends e ⊆ D := fun hs =>
        disjoint_left.mp hD he (mem_filter.mpr ⟨mem_univ _,hs⟩)
      obtain ⟨v,hv,hn⟩ := not_subset.mp ha
      exact card_pos.mpr ⟨v,mem_sdiff.mpr ⟨hv,hn⟩⟩
    have hu : (trim G D e).card ≤ 2 := (card_le_card sdiff_subset).trans_eq (G.pair e)
    omega
  · intro T hT S hS hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp hT
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hS
    exact (h _ he _ hf (fun h => hne (by rw [h]))).mono sdiff_subset sdiff_subset

omit [Fintype V] in
theorem trim_family {k : ℕ} (hr : 0 < r) (ht : D.card ≤ t)
    (hc : Cap r μ row) (hm : ∀ x, 0 < μ x → DisjointEdges G (row x))
    (hf : ∀ x, 0 < μ x → Disjoint (row x) (interior G D))
    (hk : ∀ x, 0 < μ x → (row x).card ≤ k) :
    Family r (r/t) k μ (fun x => (row x).image (trim G D)) := by
  refine ⟨hc.nn,fun x hx => trim_valid (hm x hx) (hf x hx),
    fun x hx => card_image_le.trans (hk x hx),fun U hu => ?_⟩
  simpa using trim_mass G hr ht hc U hu ∅ (by simp)

end Comparison.Matching
