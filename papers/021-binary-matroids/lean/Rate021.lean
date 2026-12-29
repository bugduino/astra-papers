import Applications021
import Mathlib.Data.Nat.Log
namespace Applications021
open Binary021
open scoped Classical

/-- An explicit rate, measured in the ground-set length. -/
def rate (N : ℕ) := (Nat.log 2 N)^2 / (1600000000 * Nat.log 2 (Nat.log 2 N))

theorem rate_budget {N k q : ℕ} (hk : 128 ≤ k) (hq : q = 2^k)
    (bounds : 2^(k*q) ≤ N ∧ N ≤ 2^(20000*k*q)) :
    2^rate N + 3*N ≤ threshold k q := by
  have two : 1 < (2:ℕ) := by decide
  have hq' : 80000 ≤ q := by
    rw [hq]
    exact (by decide : 80000 ≤ 2^17).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pos : 0 < k := by omega
  have low : q ≤ Nat.log 2 N := (Nat.le_mul_of_pos_left _ pos).trans
    (Nat.le_log_of_pow_le two bounds.1)
  have low' : k ≤ Nat.log 2 (Nat.log 2 N) :=
    Nat.le_log_of_pow_le two (hq ▸ low)
  have up : Nat.log 2 N ≤ 20000*k*q := by
    simpa only [Nat.log_pow two] using (Nat.log_mono_right (b:=2) bounds.2)
  have e : rate N * 4 ≤ k*q^2 := by
    have H := Nat.div_mul_le_self ((Nat.log 2 N)^2) (1600000000 * Nat.log 2 (Nat.log 2 N))
    apply le_of_mul_le_mul_right _ (show 0 < 400000000*k by positivity)
    calc
      _ = rate N * (1600000000*k) := by ring
      _ ≤ rate N * (1600000000 * Nat.log 2 (Nat.log 2 N)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low')
      _ ≤ _ := H
      _ ≤ _ := Nat.pow_le_pow_left up 2
      _ = _ := by ring
  have e' : 20000*k*q*4 ≤ k*q^2 := by
    calc
      _ = k*q*80000 := by ring
      _ ≤ _ := Nat.mul_le_mul_left (k*q) hq'
      _ = _ := by ring
  let a := k*q^2/4
  have h1 : 2^rate N ≤ 2^a := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  have h2 : N ≤ 2^a := bounds.2.trans (Nat.pow_le_pow_right (by decide) (by unfold a;omega))
  have hq0 : 0 < q := by omega
  have h3 : 128 ≤ k*q^2 := hk.trans (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ ≤ 4 * 2^a := by omega
    _ = 2^(2+a) := by rw [pow_add]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold a;omega)

variable {E B J K Z : Type} [Fintype E] [Fintype B] [Fintype J] [Fintype K] [Fintype Z]
variable {k q : ℕ}
theorem Results.rate_lower (r : Results E B k q) (hk : 128 ≤ k) (hq : q = 2^k) :
    let N := Fintype.card (Ground E B)
    (∀ lp : LP (Ground E B) J K Z, separates lp → 2^rate N < Fintype.card J) ∧
    (∀ lp : LP (Ground E B) J K Z, projection lp = basePoly E B → 2^rate N < Fintype.card J) ∧
    (Positive (table (E := E) (B := B)) J → 2^rate N < Fintype.card J) := by
  have e := rate_budget hk hq r.ground
  exact ⟨fun lp hs => Nat.lt_of_add_lt_add_right (e.trans_lt (r.separation lp hs)),
    fun lp hp => Nat.lt_of_add_lt_add_right (e.trans_lt (r.base lp hp)),
    fun fact => (Nat.le_add_right _ _).trans_lt (e.trans_lt (r.strict _ fact))⟩
end Applications021
