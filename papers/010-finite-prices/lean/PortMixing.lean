import Stages
namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P : Type} [Fintype I] [Fintype P] [Nonempty P]
    {n : ℕ} {G : Net I P} {r a : ℝ}

lemma iters (G : Net I P) (f : I → ℝ) (n : ℕ) : av (iter G n f) = av f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,same,ih]
lemma centered (G : Net I P) (f : I → ℝ) (c : ℝ) (n : ℕ) :
    iter G n (fun i => f i - c) = fun i => iter G n f i - c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih,iter]
    funext x; simp only [step,sub,const]
lemma damped (a : Gap G r) (f : I → ℝ) (hf : av f = 0) (hn : 0 < n) :
    energy (iter G n f) ≤ r^2*energy f := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => exact a f hf
    | succ n ih =>
      rw [iter]
      exact (calm _ _).trans (ih (by omega))

def flag (A : Finset I) (i : I) : ℝ := if i ∈ A then 1 else 0
lemma mass (A : Finset I) : av (flag A) = (A.card:ℝ)/Fintype.card I := by
  simp [av,flag,← sum_filter]
lemma value (A : Finset I) : energy (flag A) = av (flag A) := by
  unfold energy flag; simp
omit [Fintype P] [Nonempty P] in
lemma cross (f g : I → ℝ) (p : 0 < r) (hf : energy f ≤ a)
    (hg : energy g ≤ r^2*a) : av (fun i => f i * g i) ≤ r*a := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  have he : 2*r*av (fun i => f i * g i) ≤ r^2*energy f + energy g := by
    unfold energy
    rw [← scale,← scale,← add]
    apply avg_mono
    intro i
    dsimp; nlinarith [sq_nonneg (r*f i-g i)]
  nlinarith only [he,hg,mul_le_mul_of_nonneg_left hf (sq_nonneg r)]

variable [Nonempty I]
lemma mixing (b : Gap G r) (p : 0 < r) (A B : Finset I)
    (ha : av (flag A) ≤ a) (hb : av (flag B) ≤ a) (hn : 0 < n) :
    av (fun i => flag A i * iter G n (flag B) i) ≤ a^2 + r*a := by
  have he := damped b (fun i => flag B i - av (flag B)) (by rw [sub,const,sub_self]) hn
  rw [centered,center,value] at he
  have hs := cross (flag A) (fun i => iter G n (flag B) i - av (flag B))
    p ((value _).le.trans ha) (he.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (sq_nonneg _)).trans hb) (sq_nonneg _)))
  simp only [mul_sub,mul_comm _ (av (flag B)),sub,scale] at hs
  have low : 0 ≤ av (flag A) := by rw [mass]; positivity
  have ht := mul_le_mul hb ha low (low.trans ha)
  linarith

lemma pair_mix (b : Gap G r) (p : 0 < r) (A B : Finset I)
    (ha : av (flag A) ≤ a) (hb : av (flag B) ≤ a)
    (i j : Fin (n+1)) (h : i < j) :
    av (fun x : Path I P n => flag A (site G i x)*flag B (site G j x)) ≤ a^2 + r*a := by
  rw [joint G _ _ n i j h]
  exact mixing b p A B ha hb (Nat.sub_pos_of_lt h)
#print axioms pair_mix
end
end Astra.Walk
