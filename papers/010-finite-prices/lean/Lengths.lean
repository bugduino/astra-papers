import Reduction
namespace Astra.Finite
noncomputable section
open Classical

def digits (n d B : ℕ) :=
  let v := 8*(B+1)
  (2+v)*d+(3+v) + v + 405*n + 4

lemma width_bound (J D : Type) [Fintype J] [Fintype D]
    {H d B : ℕ} (size : Fintype.card D ≤ 2*Fintype.card J)
    (bound : H ≤ (2^Fintype.card J)^402) :
    lockSize J D H (grid B) d + rad (Fintype.card D) H (grid B) d ≤
    2 ^ digits (Fintype.card J) d B := by
  let n := Fintype.card J
  let v := 8*(B+1)
  let t := grid B
  let a := (2+v)*d+(3+v)
  let W := 2 ^ a
  let e := 2^n
  have hn : n ≤ e := Nat.lt_two_pow_self.le
  have he : 1 ≤ e := by unfold e; exact Nat.one_le_pow _ _ (by decide)
  have ht : 1 ≤ t := grid_pos B
  have hw : 1 ≤ W := by unfold W; exact Nat.one_le_pow _ _ (by decide)
  have u : U t d 0 = W := by
    unfold W a U
    rw [Nat.sub_zero,pow_add, pow_mul,pow_add,pow_add]
    rfl
  have hd : Fintype.card D ≤ 2*e := size.trans (Nat.mul_le_mul_left _ hn)
  have r : rad (Fintype.card D) H t d ≤ 4*W*t*e^403 := by
    rw [rad,u]
    have eq : (2*e)*(t*W*e^402) = 2*W*t*e^403 := by
      rw [pow_succ e 402]; ring
    have z := Nat.mul_le_mul hd (Nat.mul_le_mul_left (t*W) bound)
    change Fintype.card D * (t*W*H) ≤ 2*e*(t*W*e^402) at z
    rw [eq] at z
    have pos : 1 ≤ e^403 := Nat.one_le_pow _ _ he
    have q := Nat.mul_le_mul (Nat.mul_le_mul_left W ht) pos
    nlinarith only [z,q,show 0 ≤ W from Nat.zero_le _]
  let R := rad (Fintype.card D) H t d
  have hr : 1 ≤ R := by unfold R; rw [rad,u]; omega
  have le : 2*n*R + 1 + R ≤ 4*e*R := by
    nlinarith [Nat.mul_le_mul_right R hn,Nat.mul_le_mul_right R he]
  calc
    _ ≤ 4*e*R := le
    _ ≤ 4*e*(4*W*t*e^403) := Nat.mul_le_mul_left _ r
    _ = W*t*e^404*16 := by rw [pow_succ e 403]; ring
    _ ≤ W*t*e^405*16 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (by decide)))
    _ = _ := by
      change W*t*e^405*16 = 2 ^ (a+v+405*n+4)
      rw [pow_add,pow_add,pow_add, Nat.mul_comm 405,pow_mul 2 n 405]
      rfl

end
end Astra.Finite
