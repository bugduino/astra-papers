import SparseFourier
/-! Prefix predictions on a finite cube. The total squared prediction
advantage is bounded by an adaptive product test against the product law.
This replaces the conditional entropy chain rule in the paper. -/
noncomputable section
namespace Sparse
open Finset
open Real (log exp)
variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℝ} (P : Law (Finset V))

def pre (i : V) (x : Finset V) := x.filter (· < i)

def prediction (p : ℝ) (i : V) (t : Finset V) :=
  P.E (fun x => if pre i x = t then bit p i x else 0) /
  P.E (fun x => if pre i x = t then 1 else 0)

def predBit (p : ℝ) (i : V) (x : Finset V) := prediction P p i (pre i x)

def advantage (p : ℝ) (i : V) := P.E fun x => |predBit P p i x|

omit [Fintype V] in
theorem adv_nn (p : ℝ) (i : V) : 0 ≤ advantage P p i :=
  P.nn fun _ => abs_nonneg _

omit [Fintype V] in
theorem bit_abs (hp : 0 < p) (h1 : p < 1) (i : V) (x : Finset V) :
    |bit p i x| ≤ 1 := by unfold bit; rw [abs_le]; split <;> constructor <;> linarith

omit [Fintype V] in
theorem pred_bound (hp : 0 < p) (h1 : p < 1) (i : V) (t : Finset V) :
    let n := P.E (fun x => if pre i x = t then bit p i x else 0)
    let d := P.E (fun x => if pre i x = t then 1 else 0)
    |prediction P p i t| ≤ 1 ∧ prediction P p i t * d = n := by
  intro n d
  have hd : 0 ≤ d := P.nn fun x => by split <;> norm_num
  have hh : |n| ≤ d := by
    rw [abs_le]
    constructor
    · rw [← neg_one_mul]
      unfold d n
      rw [← P.mul]
      exact P.mono fun x => by
        split
        · simpa using (abs_le.mp (bit_abs hp h1 i x)).1
        · simp
    · exact P.mono fun x => by split; exact (abs_le.mp (bit_abs hp h1 i x)).2; simp
  change |n/d| ≤ 1 ∧ n/d*d = n
  rcases hd.eq_or_lt with he | hpos
  · have hn := abs_nonpos_iff.mp (hh.trans he.ge)
    simp [← he,hn]
  · rw [abs_div,abs_of_pos hpos]
    exact ⟨(div_le_iff₀ hpos).mpr (by simpa),div_mul_cancel₀ _ hpos.ne'⟩

theorem predict (hp : 0 < p) (h1 : p < 1) (i : V) (F : Finset V → ℝ) :
    P.E (fun x => F (pre i x) * bit p i x) =
    P.E (fun x => F (pre i x) * predBit P p i x) := by
  refine (P.fiber (pre i) (fun t x => F t * bit p i x)).trans ?_
  refine Eq.trans ?_ (P.fiber (pre i) (fun t _ => F t * prediction P p i t)).symm
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = F t * P.E (fun x => if pre i x = t then bit p i x else 0) := by
      rw [← P.mul]
      exact P.congr fun x => by simp [mul_ite]
    _ = _ := by
      rw [← (pred_bound P hp h1 i t).2,← mul_assoc,← P.mul]
      exact P.congr fun x => by simp [mul_ite]

def direction (p : ℝ) (i : V) (x : Finset V) : ℝ :=
  if predBit P p i x < 0 then -1 else 1

theorem adv_eq (hp : 0 < p) (h1 : p < 1) (i : V) :
    P.E (fun x => direction P p i x * bit p i x) = advantage P p i := by
  let F (t : Finset V) : ℝ := if prediction P p i t < 0 then -1 else 1
  refine (predict P hp h1 i F).trans ?_
  apply P.congr
  intro x
  change (if predBit P p i x < 0 then (-1:ℝ) else 1) * _ = _
  split
  · rename_i h; rw [abs_of_neg h,neg_one_mul]
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h),one_mul]

theorem adv_le (hp : 0 < p) (h1 : p < 1) (i : V) :
    advantage P p i ≤ P.E (fun x => |bit p i x|) := by
  rw [← adv_eq P hp h1]
  apply P.mono
  intro x
  unfold direction
  split
  · rw [neg_one_mul]; exact neg_le_abs _
  · rw [one_mul]; exact le_abs_self _

/-- A predictable product has mean one under the reference law. -/
theorem predictable_prod (hp : 0 < p) (c : V → Finset V → ℝ)
    (h : ∀ i j, j ≤ i → ∀ x, c j (x ∪ {i}) = c j x) (B : Finset V) :
    (∑ x, Frag.ber p x * ∏ j ∈ B, (1+c j x * bit p j x)) = 1 := by
  induction B using Finset.induction_on_max with
  | h0 => simp [Frag.ber_sum]
  | step i B hi ih =>
    let F (x : Finset V) := ∏ j ∈ B, (1+c j x * bit p j x)
    let G (x : Finset V) := c i x * F x
    have hg (x) : G (x ∪ {i}) = G x := by
      unfold G
      rw [h i i le_rfl]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      rw [h i j (hi j hj).le]
      simp [bit,(hi j hj).ne]
    have hh := insert_force hp i G
    simp_rw [hg] at hh
    have hn : i ∉ B := fun h => (lt_irrefl _) (hi i h)
    calc
      _ = (∑ x, Frag.ber p x * F x) +
        (∑ x, Frag.ber p x * if i ∈ x then G x else 0) -
        p * (∑ x, Frag.ber p x * G x) := by
          rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [prod_insert hn]
          by_cases h : i ∈ x <;> simp only [bit,G,F,h,if_true,if_false] <;> ring
      _ = 1 := by rw [hh,add_sub_cancel_right]; exact ih

theorem small_log {x : ℝ} (hx : |x| ≤ 1/2) : x - 2*x^2 ≤ log (1+x) := by
  have hh := abs_le.mp hx
  have hpos : 0 < 1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have he : x - 2*x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [← one_div,le_sub_comm,div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith)]
  linarith

omit [Fintype V] in
theorem direction_abs (p : ℝ) (i : V) (x : Finset V) :
    |direction P p i x| = 1 := by unfold direction; split <;> simp

end Sparse
