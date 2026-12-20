import LocalWords
namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {i B N : ℕ}

def clauseOK (x : Domain i N → Bool) (j : Labels i) :=
  ∀ a, x (field i N (j,a)) = (instanceData i).report (x ∘ primary i N) (j,a)

lemma localOK (x z : Domain i N → Bool) (j : Labels i)
    (same : ∀ t ∈ scope i N j, x t = z t) :
    clauseOK x j ↔ clauseOK z j := by
  have he (a) : x (field i N (j,a)) = z (field i N (j,a)) :=
    same _ (mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩))
  have hz : sumBits (fixed i) (x ∘ primary i N) j =
      sumBits (fixed i) (z ∘ primary i N) j := by
    unfold sumBits
    congr 1
    exact filter_congr (fun t ht => by rw [Function.comp_apply,Function.comp_apply,
      same _ (mem_union_left _ (mem_image.mpr ⟨t,ht,rfl⟩))])
  simp only [clauseOK,he,instanceData,groupData,hz]

abbrev Pattern (i N : ℕ) (j : Labels i) := ↥(scope i N j) → Bool
def stretch (j : Labels i) (a : Pattern i N j) (v : Domain i N) :=
  if h : v ∈ scope i N j then a ⟨v,h⟩ else false
def banned (i N : ℕ) (j : Labels i) : Finset (Pattern i N j) :=
  univ.filter (fun a => ¬clauseOK (stretch j a) j)
def formula (x : Domain i N → Bool) :=
  ∀ j, ∀ a ∈ banned i N j, ∃ t : ↥(scope i N j), x t.val ≠ a t

lemma exact_cnf (x : Domain i N → Bool) : word x ∈ language i N ↔ formula x := by
  simp only [language,mem_image,word_inj.eq_iff,exists_eq_right,mem_filter,mem_univ,true_and]
  constructor
  · intro hx j a ha
    by_contra! h
    apply (mem_filter.mp ha).2
    exact (localOK x _ j (fun t ht => by simpa [stretch,ht] using h ⟨t,ht⟩)).mp
      (fun r => congrFun hx (j,r))
  · intro ok
    have hc (j) : clauseOK x j := by
      by_contra bad
      let a : Pattern i N j := fun t => x t.val
      have ha : a ∈ banned i N j := mem_filter.mpr ⟨mem_univ _,mt
        (localOK (stretch j a) x j (fun t ht => by simp [stretch,ht,a])).mp bad⟩
      obtain ⟨t,ht⟩ := ok j a ha
      exact ht rfl
    funext j
    exact hc j.1 j.2

lemma per (i N : ℕ) (j : Labels i) : (banned i N j).card ≤ 2^16399 := by
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) (width _ _ _)

lemma occurrences (x : Domain i N) :
    (∑ j ∈ univ.filter (fun j => x ∈ scope i N j), (banned i N j).card) ≤
      160*2^16399 := by
  exact (sum_le_card_nsmul _ _ _ (fun j _ => per i N j)).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (load x))
#print axioms exact_cnf
#print axioms occurrences
end
end Astra.Finite.Fixed
