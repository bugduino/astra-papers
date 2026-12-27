import Agreement.Core
namespace Agreement
noncomputable section
open Finset
open scoped Classical
variable {G H : Type} [Fintype G] [Fintype H]

/-- Pull back a counting problem across an additive surjection. -/
theorem push_sum [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hs : Function.Surjective f) (g : H → ℝ) :
    (Fintype.card H:ℝ) * (∑ x, g (f x)) = (Fintype.card G:ℝ) * ∑ y, g y := by
  calc
    _ = ∑ _y : H, ∑ x, g (f x) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ y : H, ∑ x, g (f x + y) := by
      refine sum_congr rfl fun y _ => ?_
      obtain ⟨z,rfl⟩ := hs y
      simp_rw [← map_add]
      exact (Equiv.sum_comp (Equiv.addRight z) (fun x => g (f x))).symm
    _ = ∑ _x : G, ∑ y, g y := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft (f x)) g
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem push_count [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hs : Function.Surjective f) (P : H → Prop) :
    (Fintype.card H:ℝ) * #{x | P (f x)} = (Fintype.card G:ℝ) * #{y | P y} := by
  simpa only [sum_boole] using push_sum f hs (fun y => if P y then 1 else 0)

theorem product_count (P : G → H → Prop) :
    #{x : G × H | P x.1 x.2} = ∑ y, #{x | P x y} := by
  have he := Fintype.sum_prod_type (fun x : G × H => if P x.1 x.2 then (1:ℕ) else 0)
  rw [sum_comm] at he
  simpa only [sum_boole,Nat.cast_id] using he

theorem repetitions (P : G → Prop) (j : ℕ) :
    #{x : Fin j → G | ∀ i, P (x i)} = #{x | P x} ^ j := by
  let e : {x : Fin j → G // ∀ i, P (x i)} ≃ (Fin j → {x // P x}) :=
    { toFun := fun x i => ⟨x.val i,x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val,fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype] using Fintype.card_congr e

end
end Agreement
