import PublicTest
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {X : Type} [Fintype X] [Nonempty X]

def bitsFor (X : Type) [Fintype X] := Nat.log 2 (Fintype.card X)+1
abbrev Fair (X : Type) [Fintype X] := Fin (2^bitsFor X)

lemma bracket (X : Type) [Fintype X] [Nonempty X] :
    Fintype.card X < 2^bitsFor X ∧ 2^bitsFor X ≤ Fintype.card X * 2 := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  rw [bitsFor,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Fintype.card_pos.ne'))

def sampleBy (order : Fin (Fintype.card X) ≃ X) (x : Fair X) : X :=
  order ⟨x.val % Fintype.card X,Nat.mod_lt _ Fintype.card_pos⟩

lemma sample_count (order : Fin (Fintype.card X) ≃ X) (P : X → Prop)
    [DecidablePred P] [DecidablePred (P ∘ sampleBy order)] :
    (univ.filter (P ∘ sampleBy order)).card ≤ 2*(univ.filter P).card := by
  let f (z : Fair X) : Fin 2 × X :=
    (⟨z.val / Fintype.card X, (Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr
      (by rw [mul_comm]; exact z.isLt.trans_le (bracket X).2)⟩,sampleBy order z)
  have hi : Function.Injective f := by
    intro x y he
    have d : x.val / Fintype.card X = y.val / Fintype.card X :=
      congrArg Fin.val (congrArg Prod.fst he)
    have m : x.val % Fintype.card X = y.val % Fintype.card X :=
      congrArg Fin.val (order.injective (congrArg Prod.snd he))
    exact Fin.ext ((Nat.mod_add_div x.val (Fintype.card X)).symm.trans
      (by rw [d,m,Nat.mod_add_div]))
  have h : (univ.filter (P ∘ sampleBy order)).image f ⊆
      (univ : Finset (Fin 2)) ×ˢ (univ.filter P) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩⟩
  simpa only [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fin] using
    card_le_card h

theorem Rate.fair (order : Fin (Fintype.card X) ≃ X) {P : X → Prop}
    {b : ℝ} (hb : 0 ≤ b) (hp : Rate P b) :
    Rate (P ∘ sampleBy order) (2*b) := by
  unfold Rate at *
  rw [ntrue_card] at hp ⊢
  have hh := @sample_count X _ _ order P (fun z => Classical.propDecidable (P z))
    (fun z => Classical.propDecidable _)
  have h : (Fintype.card X:ℝ) ≤ Fintype.card (Fair X) := by
    rw [Fintype.card_fin]; exact_mod_cast (bracket X).1.le
  calc
    _ ≤ 2*((univ.filter P).card:ℝ) := by exact_mod_cast hh
    _ ≤ 2*(Fintype.card X*b) := by gcongr
    _ ≤ 2*(Fintype.card (Fair X)*b) := by gcongr
    _ = _ := by ring

#print axioms Rate.fair
end
end Astra.Finite
