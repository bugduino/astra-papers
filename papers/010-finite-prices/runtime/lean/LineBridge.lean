import CubicView
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed
attribute [local irreducible] Packed.U Packed.F Packed.A Packed.Q Packed.L Packed.K Packed.M Packed.D Bank.j Astra.Finite.orderedLines

theorem lineBridge {k t b : α → ℕ} (ht : Fast Γ t) (st : Small Γ t)
    (tp : ∀ x, 0 < t x) (hb : ∀ x, b x ≤ t x)
    (kt : ∀ x, k x ≤ t x)
    (c f : ∀ x, Line (k x) (t x) (b x))
    (eq : ∀ x j, (c x j).val = negLine (prime_spec (tp x)).1 j.val ∧
                  (f x j).val = posLine (prime_spec (tp x)).1 j.val) :
    Lines Γ c f := by
  intro β Δ g e j hj
  have sm : Small Δ (fun y => (j y).val) := by
    apply e.small (a:=fun x => t x*(2*t x)+t x) ((st.mul ((Small.num 2).mul st)).add st) |>.mono
    exact fun y => (j y).isLt.le.trans (Nat.add_le_add_right
      (Nat.mul_le_mul (hb (g y)) (Nat.mul_le_mul_left 2 (kt (g y)))) _)
  have w := ready (b:=fun y => t (g y)) (a:=fun y => (j y).val)
    (e.fast (a:=t) ht) (e.small (a:=t) st) (fun y => tp (g y)) hj sm
  exact And.intro
    (Fast.congr (a:=fun y => negLine (prime_spec (tp (g y))).1 (j y).val)
      (b:=fun y => (c (g y) (j y)).val) w.1 (fun y => (eq (g y) (j y)).1.symm))
    (Fast.congr (a:=fun y => posLine (prime_spec (tp (g y))).1 (j y).val)
      (b:=fun y => (f (g y) (j y)).val) w.2 (fun y => (eq (g y) (j y)).2.symm))

theorem orderTime {k t b : α → ℕ} (ht : Fast Γ t) (st : Small Γ t)
    (kp : ∀ x, 0 < k x) (tp : ∀ x, 0 < t x) (hb : ∀ x, b x ≤ t x)
    (kt : ∀ x, k x ≤ t x) (hp : ∀ x, 17 ≤ t x) :
    Lines Γ (fun x => (orderedLines (kp x) (tp x) (hb x) (kt x) (hp x)).c)
      (fun x => (orderedLines (kp x) (tp x) (hb x) (kt x) (hp x)).d) := by
  refine lineBridge ht st tp hb kt (fun x => (orderedLines (kp x) (tp x) (hb x) (kt x) (hp x)).c)
    (fun x => (orderedLines (kp x) (tp x) (hb x) (kt x) (hp x)).d) ?_
  intro x j
  exact ⟨readLeft (kp x) (tp x) (hb x) (kt x) (hp x) j,readRight (kp x) (tp x) (hb x) (kt x) (hp x) j⟩

end
end PriceTime
