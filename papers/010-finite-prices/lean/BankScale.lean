import FlagBank
import SatScale

namespace Astra.Finite.Bank
noncomputable section
open Classical Finset CNF Cert
variable {i C : ℕ}

def n (i : ℕ) := 3^(504*i)
def v (i : ℕ) := 4^(504*i)
def T (i : ℕ) := 2^(1024*i)
def s (i : ℕ) := i^8*n i^2*v i
def m (i : ℕ) := 2^60*s i
def q (i : ℕ) := 2^51*s i
def h (i : ℕ) := 2^16*s i
def r (i : ℕ) := 2^6*s i
def steps (i : ℕ) := 2^57*s i
def t (i : ℕ) := 2^60*i^8*n i^2
def l (i : ℕ) := 2^14*i*v i
def k (i : ℕ) := i^3*n i
def g (i : ℕ) := n i * (3*k i)
def b (i : ℕ) := 2^62*i^5*n i
def a (i : ℕ) := 2^20*n i
def u (i : ℕ) := 2^75*i^8*n i^3
def j (i : ℕ) := 504*i+40+4*CNF.width i
def w (i : ℕ) := 4096*(1024*i)
def W (C i : ℕ) := (2^22+200*C)*i

lemma np (i : ℕ) : 0 < n i := by unfold n; positivity
lemma vp (i : ℕ) : 0 < v i := by unfold v; positivity
lemma sp (hi : 0 < i) : 0 < s i := by have := np i; have := vp i; unfold s; positivity
lemma vp2 (i : ℕ) : v i ≤ n i^2 := by
  unfold v n
  rw [← pow_mul (3:ℕ), mul_comm (504*i) 2, pow_mul 3]
  exact Nat.pow_le_pow_left (by decide) _
lemma nv (i : ℕ) : n i ≤ v i := Nat.pow_le_pow_left (by decide) _
lemma vt (i : ℕ) : v i ≤ T i := by
  unfold v T
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
lemma bigT (hi : 2^100 ≤ i) : 2 ≤ T i := by
  rw [T]
  exact Nat.le_self_pow (by omega) _
lemma small (hi : 2^100 ≤ i) {c z : ℕ} (hc : c ≤ 2^256) (hz : z ≤ 16) :
    c*i^z ≤ T i :=
  (Scales.small (by omega : 0 < i) (Scales.polynomial_gap (by omega)) hc hz).trans
    (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 1024*i))
end
end Astra.Finite.Bank
