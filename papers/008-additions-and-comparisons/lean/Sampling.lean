import Forced
namespace Astra
noncomputable section
open Classical Finset
variable {J K X σ : Type} [Fintype J] [Fintype K] [Fintype X] [Fintype σ]
  {h : ℕ}

def Miss (P : X → Poly σ) (K : Type) [Fintype K] (h : ℕ) (y : J → X) :=
  ∃ A ∈ polyClass P, 2 * (Fintype.card (J × K) * A.card) ≤ h * Fintype.card X ∧
    2*h ≤ visits A y

lemma lower_count [Nonempty X] (P : X → Poly σ) (s : J → K) (hh : 0 < h) :
    (univ.filter (Miss (J:=J) P K h)).card * Fintype.card (J × K → X) ≤
      2 * ∑ p : (J → X) × (J × K → X), if Selected P p.2 h s then (1:ℕ) else 0 := by
  let f := fun p : (J → X) × (J × K → X) => if Selected P p.2 h s then (1:ℕ) else 0
  let e := (shuffle_twice (X:=X) s).toPerm
  change _ ≤ 2 * ∑ p, f p
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type,card_filter,sum_mul,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases hm : Miss P K h y
  · rw [if_pos hm,one_mul]
    obtain ⟨A,ha,hs,hy⟩ := hm
    refine (rare_hits (J × K) A hh hs).trans (Nat.mul_le_mul_left _ ?_)
    rw [card_filter]
    apply sum_le_sum
    intro x _
    by_cases hx : visits A x < h
    · have he : Selected P (e (y,x)).2 h s := selected_of_visits s ha hy hx
      simp only [f,if_pos he,if_pos hx,le_refl]
    · simp [hx]
  · simp [hm]

theorem miss_count [Nonempty X] (P : X → Poly σ)
    (J K : Type) [Fintype J] [Fintype K] [Nonempty K] {D : ℕ}
    (hD : ∀ i, (P i).totalDegree ≤ D) (hh : 0 < h) (hle : h ≤ Fintype.card J)
    (hc : 8 * ((Fintype.card (J × K) * D + 1)^Fintype.card σ * 2^Fintype.card J) ≤
      Fintype.card K ^ h) :
    4 * (univ.filter (Miss (J:=J) P K h)).card ≤ Fintype.card (J → X) := by
  let Ω := (J → X) × (J × K → X)
  let f := fun (s : J → K) (p : Ω) => if Selected P p.2 h s then (1:ℕ) else 0
  have hu (p : Ω) : 8 * ∑ s, f s p ≤ Fintype.card (J → K) := by
    unfold f
    rw [sum_boole,Nat.cast_id,Fintype.card_fun]
    refine (Nat.mul_le_mul_left 8 (selected_count (h:=h) P p.2 hD)).trans ?_
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add,Nat.add_sub_of_le hle]
  let m := (univ.filter (Miss (J:=J) P K h)).card
  let r := Fintype.card (J × K → X)
  let u := Fintype.card (J → K)
  have he : u * (4 * m * r) ≤ (Fintype.card (J → X) * r) * u := by
    calc
      _ = ∑ _s : J → K, 4 * (m * r) := by simp [u,mul_assoc]
      _ ≤ ∑ s : J → K, 4 * (2 * ∑ p, f s p) :=
        sum_le_sum (fun s _ => Nat.mul_le_mul_left 4 (lower_count P s hh))
      _ = ∑ p : Ω, 8 * ∑ s, f s p := by
        simp only [← mul_sum]
        rw [sum_comm]
        ring
      _ ≤ ∑ _p : Ω, u := sum_le_sum fun p _ => hu p
      _ = _ := by simp [Ω,r]
  rw [mul_comm _ u] at he
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_left he
    (show 0 < u from Fintype.card_pos)) (show 0 < r from Fintype.card_pos)

#print axioms miss_count
end
end Astra
