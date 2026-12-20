import Bounds10
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {X I D : Type} [Fintype X] [Fintype I] [Fintype D]
  {N d B : ℕ}

lemma seed_log [Nonempty X] {m : ℕ} (u : Fintype.card X ≤ 2^m) : bitsFor X ≤ m+1 := by
  apply Nat.add_le_add_right
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self _ Fintype.card_pos.ne').trans u)

def seedBound (N B : ℕ) := (N+8*(B+1)+digits N N B)*5*N

lemma seed_card (hi : Fintype.card I ≤ N) (hd : d ≤ N) (hr : Fintype.card D ≤ N) (B : ℕ) :
    Fintype.card (Sample I D (grid B) d) ≤ 2^seedBound N B := by
  let R := N+8*(B+1)+digits N N B
  let S := 2^R
  have hh : grid B*U (grid B) d 0 ≤ S := by
    let x := 8*(B+1)
    have h : U (grid B) d 0 = 2^((2+x)*d+(3+x)) := by
      rw [U,Nat.sub_zero,pow_add,pow_mul,pow_add,pow_add]; rfl
    rw [h,grid,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hm := Nat.mul_le_mul_left (2+x) hd
    dsimp only [R,digits,x] at hm ⊢
    omega
  have ht : 2 ≤ S := Nat.le_self_pow (by unfold R; omega) _
  have hx : Fintype.card I ≤ S := hi.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold R; omega)))
  have hb : grid B ≤ S :=
    (Nat.le_mul_of_pos_right _ (upos (grid_pos B) _ _)).trans hh
  have hl (j : Fin d) : level (grid B) j ≤ S := by
    refine le_trans ?_ hh
    unfold level U
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by have := grid_pos B; positivity) (by omega)))
  have hu : Fintype.card (Amps (grid B) d) ≤ S^N := by
    rw [Fintype.card_pi]
    refine le_trans (b:=∏ _j : Fin d, S) (prod_le_prod' (fun j _ => ?_)) ?_
    · rw [Fintype.card_fin]; exact hl _
    · rw [prod_const,card_univ,Fintype.card_fin]
      exact Nat.pow_le_pow_right (by omega) hd
  have h (u t : ℕ) (a : u ≤ S) (b : t ≤ N) : u^t ≤ S^N :=
    (Nat.pow_le_pow_left a t).trans (Nat.pow_le_pow_right (by omega) b)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  have hw : Fintype.card (Fin d → I) ≤ S^N := by rw [Fintype.card_fun,Fintype.card_fin]; exact h _ _ hx hd
  have hy : Fintype.card (I → Bool) ≤ S^N := by rw [report_size]; exact h _ _ ht hi
  have hz : Fintype.card (BaseDraw D (grid B) d) ≤ S^N := by
    rw [Fintype.card_fun,Fintype.card_fin]; exact h _ _ hh hr
  have hr' : Fintype.card (I → Fin (grid B)) ≤ S^N := by
    rw [Fintype.card_fun,Fintype.card_fin]; exact h _ _ hb hi
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul hw hy) (Nat.mul_le_mul hz (Nat.mul_le_mul hu hr'))) ?_
  unfold S
  rw [←pow_mul,←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (by change _ ≤ R*5*N; exact le_of_eq (by ring))
end
end Astra.Finite
