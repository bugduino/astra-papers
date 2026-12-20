import PortMixing

namespace Astra.Walk
noncomputable section
open Classical Finset Real
variable {I P : Type} [Fintype I] [Fintype P] [Nonempty I] [Nonempty P]
    {n z : ℕ} {G : Net I P} {A : Finset I}

def weight (A : Finset I) (x : I) : ℝ := if x ∈ A then 2 else 1
def tilt (G : Net I P) (A : Finset I) : ℕ → I → ℝ
  | 0,_ => 1
  | n+1,i => weight A i * step G (tilt G A n) i
def countAt (G : Net I P) (A : Finset I) (x : Path I P n) :=
  (univ.filter fun j : Fin n => site G j.castSucc x ∈ A).card

lemma generated (G : Net I P) (A : Finset I) (i : I) (n : ℕ) :
    av (fun p : Fin n → P => (2:ℝ)^countAt G A (i,p)) = tilt G A n i := by
  induction n generalizing i with
  | zero => simp [countAt,tilt]
  | succ n ih =>
    let e := (split P n).trans (Equiv.prodComm _ _)
    rw [← change e.symm (fun p => (2:ℝ)^countAt G A (i,p)),prod,tilt,step,← scale]
    apply congrArg av
    funext a
    have hh (p : Fin n → P) :
        (one G n (i,e.symm (a,p))).1 = ((G (i,a)).1,p) := by
      simp [one,peel,e]
    have eq (p : Fin n → P) : countAt G A (i,e.symm (a,p)) =
        (if i ∈ A then 1 else 0) + countAt G A ((G (i,a)).1,p) := by
      rw [countAt,countAt,card_filter,Fin.sum_univ_succ,card_filter]
      simp only [Fin.castSucc_zero,site_zero,show ∀ j : Fin n, j.succ.castSucc = j.castSucc.succ from fun _ => rfl,site_succ,hh]
    have w : (2:ℝ)^(if i ∈ A then 1 else 0 : ℕ) = weight A i := by unfold weight; split <;> simp
    simp only [eq,pow_add,w,scale,ih]

lemma grow (b : Gap G (1/2^80)) (tiny : av (flag A) ≤ 1/2^160) (f : I → ℝ) :
    energy (fun i => weight A i * step G f i) ≤ (1+1/2^150)*energy f := by
  have he := b (fun x => f x-av f) (by rw [sub,const,sub_self])
  rw [center] at he
  have eq : step G (fun x => f x-av f) = fun i => step G f i - av f :=
    by funext i; simp only [step,sub,const]
  rw [eq] at he
  have hs : energy (fun i => weight A i * step G f i) ≤
      energy (step G f) + 6*energy (fun i => step G f i-av f) + (6*(av f)^2)*av (flag A) := by
    unfold energy
    rw [← scale,← scale,← add,← add]
    apply avg_mono
    intro i
    dsimp only [weight,flag]
    split <;> nlinarith only [sq_nonneg (step G f i - 2*av f),sq_nonneg (step G f i - av f)]
  linarith only [hs,he,mul_le_mul_of_nonneg_left tiny (sq_nonneg (av f)),contraction f,calm G f,nn f]

lemma bound_moment (b : Gap G (1/2^80)) (tiny : av (flag A) ≤ 1/2^160)
    (len : n ≤ 2^140*z) :
    av (fun x : Path I P n => (2:ℝ)^countAt G A x) ≤ 2^z := by
  have ht (k : ℕ) : energy (tilt G A k) ≤ (1+1/2^150)^k := by
    induction k with
    | zero => simp [energy,tilt]
    | succ k ih =>
      rw [pow_succ']
      exact (grow b tiny (tilt G A k)).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  rw [prod]
  simp_rw [generated]
  have h : (1+(1:ℝ)/2^150)^n ≤ (2:ℝ)^(2*z) := by
    calc
      _ ≤ exp (1/2^150)^n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/2^150)]) _
      _ ≤ exp ((z:ℝ)*(1/2)) := by
        rw [← exp_nat_mul,exp_le_exp]
        have hl : (n:ℝ) ≤ 2^140*(z:ℝ) := by exact_mod_cast len
        linarith only [hl,Nat.cast_nonneg (α:=ℝ) z]
      _ ≤ (2:ℝ)^z := by
        rw [exp_nat_mul]
        apply pow_le_pow_left₀ (by positivity)
        rw [← neg_neg (1/2:ℝ),exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
        linarith [Real.add_one_le_exp (-(1/2))]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_comm (2:ℕ),pow_mul] at h
  exact le_of_sq_le_sq ((contraction _).trans ((ht _).trans h)) (by positivity)

lemma walk_tail (b : Gap G (1/2^80)) (tiny : av (flag A) ≤ 1/2^160)
    (len : n ≤ 2^140*z) :
    2^z * (univ.filter fun x : Path I P n => 2*z ≤ countAt G A x).card ≤
      Fintype.card (Path I P n) := by
  let S := univ.filter fun x : Path I P n => 2*z ≤ countAt G A x
  have lo (x) (hx : x ∈ S) : (2:ℝ)^(2*z) ≤ 2^countAt G A x :=
    pow_le_pow_right₀ (by norm_num) (mem_filter.mp hx).2
  have e := (sum_le_sum lo).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => by positivity))
  have hi := bound_moment b tiny len
  rw [av,div_le_iff₀ (by positivity)] at hi
  rw [sum_const,nsmul_eq_mul,two_mul,pow_add,← mul_assoc,mul_comm (S.card:ℝ),mul_comm] at e
  have h := le_of_mul_le_mul_left (e.trans hi) (by positivity : (0:ℝ)<2^z)
  exact_mod_cast h
#print axioms walk_tail
end
end Astra.Walk
