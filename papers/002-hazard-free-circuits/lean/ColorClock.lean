import ColorSweep

/-! Charge all colors before filtering, all candidate maps on each
pass, and every position of the field even on failed tests. -/
namespace Hazard.Build.Costed
open BinaryField.Scan Recolor
variable {K : Type} [DecidableEq K] [Fintype K]

def filterTime (q n : ℕ) := loop n (loop q (q+2*q+6)+1)
def voteTime (q n b : ℕ) := filterTime q n+n+n+2*b+4
def sweepTime (q n b l t : ℕ) := loop t (loop l (voteTime q n b)+1+filterTime q n)

theorem keep_le (xs : List K) (full : ∀ i, i ∈ xs) (nd : xs.Nodup) (S : List (Request K))
    (v : Bool) (f : K → Color) (n : ℕ) (sn : S.length ≤ n) :
    (keep xs f v S).cost ≤ filterTime xs.length n := by
  refine (select_le _ S _ ?_).trans (loop_le sn le_rfl)
  intro r _
  have small := (Finset.card_le_univ r.1).trans (length_eq xs nd full).symm.le
  apply Nat.add_le_add_right
  apply visit_le
  intro i _
  exact Nat.add_le_add_right (Nat.add_le_add_right small _) _

theorem pick_le (xs : List K) (full : ∀ i, i ∈ xs) (nd : xs.Nodup) (S : List (Request K))
    (b : ℕ) (fs : List (K → Color)) (n : ℕ) (sn : S.length ≤ n) :
    (pick xs fs b S).cost ≤ loop fs.length (voteTime xs.length n b)+1 := by
  apply Nat.add_le_add_right
  apply first_le
  intro f _
  have sk : (keep xs f true S).out.length ≤ n := by
    rw [keep_eq xs full]
    exact (List.length_filter_le _ _).trans sn
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (keep_le xs full nd S true f n sn) sn) sk) _) _

theorem sweep_le (xs : List K) (full : ∀ i, i ∈ xs) (nd : xs.Nodup) (S : List (Request K))
    (b : ℕ) (fs : List (K → Color)) (n t : ℕ) (sn : S.length ≤ n) :
    (sweep xs fs b t S).cost ≤ sweepTime xs.length n b fs.length t := by
  induction t generalizing S with
  | zero => simp [sweep,sweepTime,loop]
  | succ t ih =>
    let f := (pick xs fs b S).out
    have sk : (keep xs f false S).out.length ≤ n := by
      rw [keep_eq xs full]
      exact (List.length_filter_le _ _).trans sn
    specialize ih _ sk
    have h := pick_le xs full nd S b fs n sn
    have g := keep_le xs full nd S false f n sn
    simp only [sweep,sweepTime,loop,Nat.succ_mul,f] at *
    omega

def mapsTime (b q : ℕ) :=
  vecTime q 3 (3^q) + startTime q + sweepTime q (2^q*3^q) b (3^q) (rounds b q)
    + q + 2*b + 6

theorem maps_le (xs : List K) (nd : xs.Nodup) (full : ∀ i, i ∈ xs) (b : ℕ) :
    (buildMaps xs b).cost ≤ mapsTime b xs.length := by
  let fs := Greedy.colors xs
  have he : (vectors [Color.A,.B,.U] Color.U xs).out = fs := vectors_eq _ _ _
  have hf : fs.length = 3^xs.length := by unfold fs; rw [Greedy.colors,functions_length]; rfl
  have h := vectors_le [Color.A,.B,.U] Color.U xs xs.length 3 (3^xs.length)
    le_rfl le_rfl (by decide) le_rfl
  have hi := (init_spec xs nd full b).2.2
  have sl : (init xs fs b).out.length ≤ 2^xs.length*3^xs.length := by
    rw [← raw_len]
    simp only [init,select_eq]
    exact List.length_filter_le _ _
  have hx := sweep_le xs full nd _ b fs _ (rounds b xs.length) sl
  rw [hf] at hx
  simp only [buildMaps,he,mapsTime]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add h hi) hx) _) _) _

theorem maps_mono {b c q r : ℕ} (a : b ≤ c) (d : q ≤ r) : mapsTime b q ≤ mapsTime c r := by
  unfold mapsTime vecTime startTime sweepTime voteTime filterTime rounds pairTime loop
  repeat' first | exact le_rfl | assumption | apply Nat.add_le_add | apply Nat.mul_le_mul |
    apply Nat.pow_le_pow_right (by decide)


open Packing
theorem loop_small {a b : Input → ℕ} (x : Small a) (y : Small b) :
    Small (fun i => loop (a i) (b i)) :=
  (x.times (y.add (number 3))).add (number 1)

theorem vec_small {a b c : Input → ℕ} (x : Small a) (y : Small b) (z : Small c) :
    Small (fun i => vecTime (a i) (b i) (c i)) := by
  have p := (loop_small (y.times z) (number 2)).add (loop_small y (loop_small z (number 3)))
  exact (x.times (p.add (number 2))).add (number 2)

theorem tariff {a b : Input → ℕ} (x : Small a) (y : Small b)
    (u : Small (fun i => 2^(a i))) (v : Small (fun i => 3^(a i)))
    (s : Small (fun i => 3^(2*b i))) :
    Small (fun i => mapsTime (b i) (a i)) := by
  have t := (number 2).times y
  have l := u.times v
  have prep := (((vec_small x (number 2) u).add
    (loop_small u (loop_small x (x.add (number 2))))).add
    (loop_small u (loop_small v (number 3)))).add (loop_small l (x.add (number 3)))
  have f := loop_small l ((loop_small x ((x.add ((number 2).times x)).add
    (number 6))).add (number 1))
  have g := (((f.add l).add l).add t).add (number 4)
  have r := (((number 3).times x).add (number 1)).times s
  have w := loop_small r (((loop_small v g).add (number 1)).add f)
  exact (((((vec_small x (number 3) v).add prep).add w).add x).add t).add (number 6)

theorem width_small : Small (fun x => Packing.width x.n+1) := by
  apply dominated (poly_width 1)
  intro x
  rw [pow_one]
  exact Nat.lt_two_pow_self.le

theorem triple {a : Input → ℕ} (h : Small (fun i => 2^(a i))) :
    Small (fun i => 3^(a i)) := by
  refine dominated (h.power 2) fun i => ?_
  change 3^a i ≤ (2^a i)^2
  rw [← pow_mul, mul_comm (a i) 2,pow_mul 2 2]
  exact Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) _

theorem exp_width (c d : ℕ) :
    Small (fun x => 2^(c*(Packing.width x.n+1)^d)) := by
  apply dominated ((poly_width d).power c)
  intro x
  rw [← pow_mul, mul_comm c]

theorem maps_small : Small (fun x =>
    mapsTime (Packing.width x.n + 1) (32*(Packing.width x.n + 1)^5)) := by
  have h := exp_width 2 1
  simp only [pow_one] at h
  exact tariff ((number 32).times (width_small.power 5)) width_small
    (exp_width 32 5) (triple (exp_width 32 5)) (triple h)

end Hazard.Build.Costed
