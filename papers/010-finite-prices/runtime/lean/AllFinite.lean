import PacketClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {m n a b l : α → ℕ}

theorem allFin (d : Domain Γ (fun x => Fin (n x))) (p : ∀ x, Fin (n x) → Prop)
    (t : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ j : ∀ y, Fin (n (g y)), Fast Δ (fun y => (j y).val) →
      Test Δ (fun y => p (g y) (j y))) :
    Test Γ (fun x => ∀ j, p x j) := by
  have v := d.natSum (fun x j => if p x j then 0 else 1)
    (by intro β Δ g e j k; exact (t e j k).select (.num 0) (.num 1))
  apply (v.eq (.num 0)).iff
  intro x; simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

theorem someFin (d : Domain Γ (fun x => Fin (n x))) (p : ∀ x, Fin (n x) → Prop)
    (t : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ j : ∀ y, Fin (n (g y)), Fast Δ (fun y => (j y).val) →
      Test Δ (fun y => p (g y) (j y))) :
    Test Γ (fun x => ∃ j, p x j) := by
  have v := allFin d (fun x j => ¬ p x j) (by intro β Δ g e j k; exact (t e j k).not)
  exact v.not.iff fun x => by simp

lemma Domain.four (d : Domain Γ (fun x => Fin (n x))) :
    Domain Γ (fun x => Fin (4*n x)) :=
  ⟨(Fast.num 4).mul d.length,(Small.num 4).mul d.bound,
    fun x => Nat.mul_pos (by decide : 0 < 4) (d.pos x)⟩
lemma Domain.width (d : Domain Γ (fun x => Fin (n x))) :
    Domain Γ (fun x => Fin (CNF.width (n x))) := by
  have e (x) : CNF.width (n x) = PriceTime.width (n x) := if_neg (Nat.ne_of_gt (d.pos x))
  exact ⟨d.length.cnf,d.length.bits.mono (fun x => (e x).le),
    fun x => by rw [finSize,e]; exact Nat.succ_pos _⟩

lemma Domain.twoWidth (d : Domain Γ (fun x => Fin (n x))) :
    Domain Γ (fun x => Fin (2^CNF.width (n x))) := by
  refine ⟨(Fast.num 2).power d.width.length d.width.bound,((Small.num 2).mul d.bound).mono ?_,
    fun _ => Nat.two_pow_pos _⟩
  intro x; simp only [finSize,CNF.width, if_neg (Nat.ne_of_gt (show 0 < n x from d.pos x)),pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.ne_of_gt (d.pos x)))

theorem Test.or {P Q : α → Prop} (p : Test Γ P) (q : Test Γ Q) :
    Test Γ (fun x => P x ∨ Q x) := (p.not.and q.not).not.iff fun _ => by tauto

end
end PriceTime
