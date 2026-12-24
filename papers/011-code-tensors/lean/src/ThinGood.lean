import BadSamples
noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical ComplexConjugate
variable {V A Q : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [Fintype Q] [DecidableEq Q] {n d : ℕ}

def useful (b : V → labels Q n) (R : V → Finset V) (S : Finset V) (d : ℕ) (ω : sample Q n) :=
  S.filter (fun i => live ω (b i) ∧ ¬ crowded b R d i ω)

omit [Fintype Q] [DecidableEq Q] in
theorem thin_good (b : V → labels Q n) (R : V → Finset V) (S : Finset V)
    (e : V → V → Prop) (hs : ∀ i j, e i j → e j i)
    (inc : ∀ i j, j ∈ S → e i j → j ∈ R i)
    (ω : sample Q n) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ U : Finset V, U ⊆ useful b R S d ω ∧
       (∀ i ∈ U, ∀ j ∈ U, e i j → i=j) ∧
       ∑ i ∈ useful b R S d ω, w i ≤ (d+1:ℝ) * ∑ i ∈ U, w i := by
  let T := useful b R S d ω
  let f (i j : V) := i ∈ T ∧ j ∈ T ∧ e i j
  have E (i) (hi : i ∈ T) : (neighbours f i).card ≤ d := by
    have H := (mem_filter.mp hi).2.2
    apply le_trans _ (le_of_not_gt H)
    apply card_le_card
    intro j hj
    have ne (g : V → V → Prop) (h : j ∈ neighbours g i) : j ≠ i ∧ g i j := (mem_filter.mp h).2
    obtain ⟨_,_,hj',hij⟩ := ne f hj
    obtain ⟨mem,h,_⟩ := mem_filter.mp hj'
    exact mem_filter.mpr ⟨inc _ _ mem hij,h⟩
  obtain ⟨U,hu,hU,B⟩ := weighted_greedy f (fun i j a => ⟨a.2.1,a.1,hs _ _ a.2.2⟩) w hw d T E
  exact ⟨U,hu,fun i hi j hj h => hU i hi j hj ⟨hu hi,hu hj,h⟩,B⟩

variable (p : Law)
def goodPart (a : V → A) (b : V → labels Q n) (z : V → ℂ) (R : V → Finset V)
    (S : Finset V) (d : ℕ) (u : sample Q n × A) :=
  ∑ i ∈ useful b R S d u.1, if u.2 = a i then
    (Real.sqrt (sampleProb p u.1) : ℂ) * (kernel p u.1 (b i) * z i) else 0

def whole (a : V → A) (b : V → labels Q n) (z : V → ℂ) (u : sample Q n × A) :=
  ∑ i, if u.2 = a i then
    (Real.sqrt (sampleProb p u.1) : ℂ) * (kernel p u.1 (b i) * z i) else 0

omit [Fintype A] [DecidableEq V] [DecidableEq Q] in
theorem split_good (a : V → A) (b : V → labels Q n) (z : V → ℂ) (R : V → Finset V)
    (S : Finset V) (d : ℕ) (supp : ∀ i, i ∉ S → z i = 0) :
    whole p a b z = goodPart p a b z R S d + badPart p a b z R d := by
  funext u
  rw [Pi.add_apply,whole,goodPart,useful,sum_filter,badPart,
    ← sum_subset (subset_univ S) (f := fun i =>
      if u.2 = a i then (Real.sqrt (sampleProb p u.1) : ℂ) * (kernel p u.1 (b i) * z i) else 0)
      (fun i _ h => by simp [supp i h]),
    ← sum_subset (subset_univ S) (f := fun i =>
      columnAt p (a i) (b i) (z i) (crowded b R d i) u)
      (fun i _ h => by simp [columnAt,supp i h]), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : live u.1 (b i)
  · by_cases e : crowded b R d i u.1 <;> simp [columnAt,h,e]
  · simp [columnAt,h,not_live p h]

end Candidate.Mask
