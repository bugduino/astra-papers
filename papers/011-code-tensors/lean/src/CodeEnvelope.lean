import PrefixMaximum

noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  {I J : Finset R} {S : R → Finset A} {r j : ℕ} {n : ℝ} (C : HalfCode R A r)

def positions (f : ↥J → Option A) : Finset R :=
  (univ.filter fun i => f i ≠ none).map (Function.Embedding.subtype (· ∈ J))

def prescribed (I : Finset R) (S : R → Finset A) (f : ↥J → Option A) :
    Finset ↥C.words :=
  univ.filter fun x => kept I S x.val ∧ ∀ i, f i ≠ none → f i = some (x.val i.val)

omit [Fintype A] [DecidableEq R] in
theorem prescribed_fibre (f : ↥J → Option A) :
    Fibre I S (positions f) (prescribed C I S f) := by
  refine ⟨fun x hx => (mem_filter.mp hx).2.1, ?_⟩
  intro x hx y hy i hi
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  have E := (mem_filter.mp ha).2
  exact Option.some.inj (((mem_filter.mp hx).2.2 a E).symm.trans ((mem_filter.mp hy).2.2 a E))

/-- A simultaneous envelope on the whole finite product space for all
prescriptions on J and all j+1 supplied prefixes. No union bound over
phase choices, projection plans or test vectors is needed. -/
theorem codeEnvelope (J : Finset R) (K : Fin (j+1) → Finset R)
    (hlen : ∀ k, (K k).card ≤ j) (p : Law) (inv : p.θ*n = 1)
    (level : ∏ i ∈ I, p.θ * (S i).card ≤ 1) {h : ℕ} (hh : 0 < h) :
    ∃ F : (R → A → Fin 5) → ℝ, (∀ ω, 0 ≤ F ω) ∧
    (∀ k (f : ↥J → Option A), Disjoint (positions f) I →
      r ≤ (positions f).card + I.card → (positions f).card + (K k).card ≤ r →
      Disjoint (K k) I → Disjoint (K k) (positions f) →
      ∀ ω, survivors (K k) (prescribed C I S f) (cells ω) ≤
          F ω * n^(r-(positions f).card-(K k).card)) ∧
    (∑ ω, allProb p ω * F ω^2)^h ≤
      ((j+1:ℕ):ℝ) * ((Fintype.card A:ℝ)+1)^J.card * (((2*h:ℕ):ℝ)^j)^(2*h) := by
  let L := Fin (j+1) × (↥J → Option A)
  let valid (l : L) := Disjoint (positions l.2) I ∧
      r ≤ (positions l.2).card + I.card ∧ (positions l.2).card + (K l.1).card ≤ r ∧
      Disjoint (K l.1) I ∧ Disjoint (K l.1) (positions l.2)
  let D (l : L) (ω : R → A → Fin 5) :=
    if valid l then survivors (K l.1) (prescribed C I S l.2) (cells ω) /
      n^(r-(positions l.2).card-(K l.1).card) else 0
  have hn : 0 < n := pos_of_mul_pos_right (by rw [inv]; norm_num : 0 < p.θ*n) p.pos.le
  have non : (univ : Finset L).Nonempty := ⟨(0,fun _ => none),mem_univ _⟩
  choose pick mem best using fun ω => exists_max_image univ (fun l => D l ω) non
  let F (ω) := D (pick ω) ω
  refine ⟨F,?_,?_,?_⟩
  · intro ω
    unfold F D
    split
    · apply div_nonneg _ (by positivity)
      apply sum_nonneg
      intro x _
      unfold requiredCells
      split <;> norm_num
    · exact le_rfl
  · intro k f d lo hi ki kt ω
    apply (div_le_iff₀ (by positivity)).mp
    have H := best ω (k,f) (mem_univ _)
    change D (k,f) ω ≤ F ω at H
    rw [show D (k,f) ω = _ from if_pos (show valid (k,f) from ⟨d,lo,hi,ki,kt⟩)] at H
    exact H
  · have card : (univ : Finset L).card = (j+1)*(Fintype.card A+1)^J.card := by
      simp [L,Fintype.card_fun]
    have probability : ∑ ω : R → A → Fin 5, allProb p ω = 1 := by
      simpa [requiredCells,mass] using (cellLaw (R := R) (A := A) p ∅ (fun _ => ∅))
    have estimate := prefixMaximum (Ω := R → A → Fin 5) (L := L)
      (@allProb R A _ _ p) (@allProb_nonneg R A _ _ p) probability
      univ D F (fun ω => ⟨pick ω,mem ω,rfl⟩) h j
    rw [card] at estimate
    push_cast at estimate ⊢
    apply estimate
    intro l _
    by_cases v : valid l
    · simp only [D,v,if_true]
      obtain ⟨d,lo,hi,ki,kt⟩ := v
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        prefixRatio (prescribed_fibre C l.2) d lo hi ki kt p inv level
          (w := 2*h) (by omega) (hlen l.1)
    · have hp : 2*h ≠ 0 := by omega
      simp only [D,v,if_false,zero_pow hp,mul_zero,sum_const_zero]
      positivity
end Candidate.Mask
