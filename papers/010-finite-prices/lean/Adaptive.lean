import Debit

/-! The sampler draws coordinates uniformly with replacement. All other
randomness may be fixed. The sets at children may depend on the entire
past and may be empty. -/
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I X : Type} [Fintype I] {S T : Set X} {K : Space I}
    {l : Tape I X} {k ell g R h d : ℕ}

def Path (l : Tape I X) : (d : ℕ) → Set X → ((Fin d → I) → Set X) → Prop
  | 0, S, leaf => ∀ a, leaf a ⊆ S
  | d+1, S, leaf => ∀ i, ∃ T ⊆ S, Safe T (flatAt i) l ∧
      Path l d T (fun a => leaf (Fin.cons i a))

lemma Path.sub {leaf} (p : Path l d S leaf) (a) : leaf a ⊆ S := by
  induction d generalizing S with
  | zero => exact p a
  | succ d ih =>
    obtain ⟨⟨i,v⟩,rfl⟩ := Fin.consEquiv (fun _ : Fin (d+1) => I) |>.surjective a
    obtain ⟨T,ts,_,r⟩ := p i
    exact (ih r v).trans ts

def heavy (g : ℕ) (l : Tape I X) (leaf : (Fin d → I) → Set X) : ℝ :=
  ∑ a, if g ≤ count (leaf a) l then 1 else 0

lemma heavy_step {leaf : (Fin (d+1) → I) → Set X} :
    heavy g l leaf = ∑ i : I, heavy g l (fun a : Fin d → I => leaf (Fin.cons i a)) := by
  unfold heavy
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => I)),Fintype.sum_prod_type]
  rfl

lemma pow_budget {j : ℕ} (hj : j+ell ≤ k) (p : 0 < ell) :
    (2:ℝ)^(j/ell) ≤ 2^(k/ell)/2 := by
  have t := Nat.div_le_div_right (c:=ell) hj
  rw [Nat.add_div_right _ p] at t
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) t

theorem heavy_bound (ord : Ordered l) (far : Apart K h) (rob : Robust K g ell R h)
    (cost : ell * R ≤ g) (hn : 0 < g) (p : 0 < ell) (size : h ≤ Fintype.card I)
    (safe : Safe S K l) (credit : Credit K ell S l k)
    {leaf} (path : Path l d S leaf) :
    heavy g l leaf ≤ 2^(k/ell) * (Fintype.card I - (h:ℝ)/2)^d := by
  let c : ℝ := Fintype.card I - (h:ℝ)/2
  have cp : 0 ≤ c := by
    have le : (h:ℝ) ≤ Fintype.card I := by exact_mod_cast size
    unfold c
    linarith [Nat.cast_nonneg (α:=ℝ) h]
  change _ ≤ 2^(k/ell)*c^d
  induction d generalizing S k with
  | zero =>
    have hp : (1:ℝ) ≤ 2^(k/ell) := one_le_pow₀ (by norm_num)
    simp only [heavy,pow_zero,mul_one,Fintype.sum_unique]
    split <;> linarith
  | succ d ih =>
    by_cases large : g ≤ count S l
    case neg =>
      have lt (a) : ¬g ≤ count (leaf a) l :=
        fun e => large (e.trans (count_mono (path.sub a) l))
      simp only [heavy,if_neg (lt _),sum_const_zero]
      positivity
    let A := univ.filter (Pays K ell k S l)
    have hA : (h:ℝ) ≤ A.card := by
      exact_mod_cast progress ord safe far rob cost large hn credit
    let t := (2:ℝ)^(k/ell)*c^d
    have tn : 0 ≤ t := by unfold t; positivity
    rw [heavy_step]
    calc
      _ ≤ ∑ i : I, (t - if i ∈ A then t/2 else 0) := by
        apply sum_le_sum
        intro i _
        obtain ⟨T,sub,st,pa⟩ := path i
        by_cases hi : i ∈ A
        · rw [if_pos hi]
          obtain ⟨j,hj,hc⟩ := (mem_filter.mp hi).2 T sub st
          apply (ih (safe.restrict sub) hc pa).trans
          have b := mul_le_mul_of_nonneg_right (pow_budget hj p) (pow_nonneg cp d)
          unfold t
          linarith
        · rw [if_neg hi,sub_zero]
          exact ih (safe.restrict sub) (credit.mono sub) pa
      _ ≤ _ := by
        rw [sum_sub_distrib,← sum_filter]
        have e : univ.filter (fun i => i ∈ A) = A := by ext; simp
        rw [e,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,pow_succ]
        conv_rhs => rw [← mul_assoc]
        change _ ≤ t*c
        unfold c
        nlinarith
end
end Astra.Finite
