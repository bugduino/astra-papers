import Cells

namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I J C : Type} {T d : ℕ}

def sign (x : Bool) : ℝ := if x then 1 else -1
lemma sign_ne (x : Bool) : sign x ≠ 0 := by cases x <;> norm_num [sign]
@[simp] lemma abs_sign (x : Bool) : |sign x| = 1 := by cases x <;> norm_num [sign]

def U (T d j : ℕ) := (4*T)^(d-j)*(8*T)
def scale (T : ℕ) {d : ℕ} (j : Fin d) : ℝ := U T d (j.val+1)
def level (T : ℕ) {d : ℕ} (j : Fin d) := T * U T d (j.val+1)
abbrev Amps (T d : ℕ) := (j : Fin d) → Fin (level T j)

lemma upos (hp : 0 < T) (d j) : 0 < U T d j := by unfold U; positivity
lemma lpos (hp : 0 < T) (j : Fin d) : 0 < level T j := Nat.mul_pos hp (upos hp _ _)

def amplitude (e : Amps T d) (j : Fin d) : ℝ := level T j + ((e j).val : ℝ)
def shift (ix : I → J) (e : Amps T d) (a : Fin d → I) (v : Fin d → Bool)
    (j : Fin d) := amplitude e j • axis (ix (a j)) (sign (v j))
def before (ix : I → J) (center : C → V J) (e : Amps T d)
    (a : Fin d → I) (v : Fin d → Bool) (c : C) (k : ℕ) : V J :=
  center c + ∑ j ∈ univ.filter (fun j : Fin d => j.val < k), shift ix e a v j
def testAt (ix : I → J) (center : C → V J) (e : Amps T d)
    (a : Fin d → I) (v : Fin d → Bool) (c : C) (j : Fin d) :=
  before ix center e a v c (j.val+1)

lemma test_causal (ix : I → J) (center : C → V J) (e : Amps T d) :
    Causal (testAt ix center e) := by
  intro c a b v w j he hv
  unfold testAt before
  congr 1
  apply sum_congr rfl
  intro t ht
  have le : t ≤ j := Nat.le_of_lt_succ (mem_filter.mp ht).2
  rw [shift,shift,he t le,hv t le]

lemma before_step (ix : I → J) (center : C → V J) (e : Amps T d)
    (a : Fin d → I) (v : Fin d → Bool) (c : C) (j : Fin d) :
    testAt ix center e a v c j = before ix center e a v c j.val + shift ix e a v j := by
  let B := univ.filter fun k : Fin d => k.val < j.val
  have set : (univ.filter fun k : Fin d => k.val < j.val+1) = insert j B := by
    ext k
    simp [B,Fin.ext_iff]
    omega
  unfold testAt before
  rw [set,sum_insert (show j ∉ B by simp [B]),add_comm (shift ix e a v j),add_assoc]

lemma test_slice [Fintype J] (ix : I → J) (center : C → V J) (e : Amps T d)
    (a : Fin d → I) (v : Fin d → Bool) (c : C) (j : Fin d) (r : Fin (level T j)) :
    testAt ix center (Function.update e j r) a v c j =
    draw (before ix center e a v c j.val + (level T j:ℝ) • axis (ix (a j)) (sign (v j)))
      (direction ix (a j) (sign (v j))) (fun _ => r) := by
  have eq : before ix center (Function.update e j r) a v c j.val =
      before ix center e a v c j.val := by
    unfold before
    congr 1
    apply sum_congr rfl
    intro k hk
    have ne : k ≠ j := ne_of_lt (show k < j from (mem_filter.mp hk).2)
    simp [shift,amplitude,ne]
  rw [before_step,eq]
  ext i
  simp [draw,direction,shift,amplitude,add_mul,add_assoc]

lemma nested (hp : 0 < T) (ix : I → J) (center : C → V J) (e : Amps T d)
    (a : Fin d → I) (v : Fin d → Bool) (c : C) (q : V J)
    (endbox : Within q (before ix center e a v c d) (U T d d)) :
    ∀ k ≤ d, Within q (before ix center e a v c k) (U T d k) := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact endbox
  | of_succ k hk ih =>
    let j : Fin d := ⟨k,hk⟩
    have eq : U T d k = 4*level T j := by
      unfold level U
      rw [show d-k = d-(j.val+1)+1 by simp [j]; omega,pow_succ]
      ring
    have width : (U T d (k+1):ℝ) ≤ level T j := by
      exact_mod_cast (Nat.le_mul_of_pos_left (U T d (k+1)) hp)
    have amp : amplitude e j ≤ 2*(level T j:ℝ) := by
      have hh : ((e j).val:ℝ) ≤ level T j := by exact_mod_cast (e j).isLt.le
      unfold amplitude
      linarith
    intro i
    have b := ih i
    change |q i-testAt ix center e a v c j i| ≤ _ at b
    rw [before_step,Pi.add_apply] at b
    have bd : |shift ix e a v j i| ≤ 2*(level T j:ℝ) := by
      have nn : 0 ≤ amplitude e j := by unfold amplitude; positivity
      simp only [shift,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg nn,axis]
      split
      · simpa using amp
      · simp
    rw [eq,Nat.cast_mul,Nat.cast_ofNat]
    change |q i-before ix center e a v c j.val i| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp b).1,(abs_le.mp bd).1],
      by linarith [(abs_le.mp b).2,(abs_le.mp bd).2]⟩

end
end Astra.Finite
