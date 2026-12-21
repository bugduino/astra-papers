import Clock
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

lemma square (n : ℕ) : n ≤ n^2 := by
  rw [sq]; cases n with
  | zero => decide
  | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
lemma wmono {a b : ℕ} (h : a ≤ b) : width a ≤ width b :=
  Nat.succ_le_succ (Nat.log_mono_right h)
lemma wpos (n : ℕ) : 1 ≤ width n := Nat.succ_pos _
lemma wpow (x k : ℕ) : width (x^k) ≤ width x*k+1 := by
  apply width_le
  rw [pow_mul]; exact Nat.pow_le_pow_left (natBound _).le _
lemma powCharge (x k : ℕ) :
    width x*(k+1)+width k+1 ≤ (k+1)*(width x*(k+1)+width k+1)^2 :=
  (square _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
lemma item (f : ℕ → ℕ) {j n : ℕ} (h : j < n) :
    f j ≤ ∑ j ∈ range n, f j :=
  single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
lemma enough (a b : ℕ) : a ≤ a+b := Nat.le_add_right ..
lemma wfork (g t : ForkOps) (n s : ℕ) :
    width (g.go n s) ≤ g.ticks t n s := by
  cases n
  · rw [ForkOps.go,ForkOps.ticks,forkCharge]
    apply le_trans _ (square _); omega
  · rw [ForkOps.go,ForkOps.ticks]
    refine le_trans (le_trans ?_ (square _)) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    omega

theorem fitsTime (c : Code) (v : List ℕ) : width (c.run v) ≤ c.time v := by
  induction c generalizing v with
  | tail c ih => rw [Code.run,Code.time]; exact (ih _).trans (Nat.le_add_left ..)
  | val k => rfl
  | arg k => rw [Code.run,Code.time]; exact Nat.le_add_left ..
  | bin o a b _ _ =>
    rw [Code.run,Code.time]
    exact (op_width ..).trans ((square _).trans (Nat.le_add_left ..))
  | power p q _ _ =>
    rw [Code.run,Code.time]
    have h := powCharge (p.run v) (q.run v)
    have m := wpow (p.run v) (q.run v)
    simp only [Nat.mul_succ] at h; rw [Nat.mul_succ (width _)]; omega
  | last n p _ _ =>
    rw [Code.run,Code.time]
    apply (wmono (Nat.findGreatest_le _)).trans
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (item _ (Nat.succ_pos _))
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (square _); omega
  | total n p _ _ =>
    rw [Code.time]
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (item _ (Nat.succ_pos _))
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (square _); omega
  | loop n a p _ ha _ =>
    rw [Code.time,Code.run]
    cases n.run v with
    | zero => exact (ha _).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
    | succ k =>
      rw [sum_range_succ]
      exact le_trans (le_trans (by omega) (square _))
        ((Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..)))
  | fork n s a b c d j _ _ _ _ _ _ _ =>
    rw [Code.time,Code.run]; exact (wfork ..).trans (Nat.le_add_left ..)
end PriceTime.Binary
