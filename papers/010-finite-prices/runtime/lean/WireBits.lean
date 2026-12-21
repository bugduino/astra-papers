import WiredFormula
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
open Astra.Cert Astra.Finite.Packed
variable {i o l B : α → ℕ} {x : ∀ y, Seeds (i y) (o y) (l y) (B y)}
attribute [local irreducible] Packed.U Packed.F Packed.A Packed.Q Packed.L Packed.K Packed.M Packed.D Bank.j Astra.Finite.orderedLines

lemma digitTest (n j : ℕ) : digitAt j (n:ℤ) = n.testBit j := by
  induction j generalizing n with
  | zero =>
    simp only [digitAt,oddBit,Nat.testBit_to_div_mod,pow_zero,Nat.div_one]
    congr 1; exact_mod_cast rfl
  | succ j ih =>
    rw [digitAt,←show ((n/2:ℕ) : ℤ) = (n:ℤ)/2 from Int.ofNat_ediv _ _,ih]
    simp only [Nat.testBit_to_div_mod,Nat.div_div_eq_div_mul,pow_succ']
lemma binTime {I J : α → Type} [∀ x,Fintype (I x)] [∀ x, Radix (I x)] [∀ x,Radix (J x)]
    {G : ∀ x,Groups (I x) (J x)} {v : ∀ x,I x → Bool}
    (m : Domain Γ I) (row : RowTime Γ (fun x => groupInts (G x)))
    (y : KeyT Γ v) : MapT Γ (fun x => binWire (G x) (v x)) := by
  intro β Δ g e j k
  have r : RowTime Δ (fun x => groupInts (G (g x))) := by
    intro γ Ξ r h; exact row (e.comp h)
  apply (groupReport (G:=fun x => G (g x)) (v:=fun x => v (g x)) (j:=j)
    (m.extend e) r (e.fast y) k).congr
  intro x; simp only [binWire,digitTest,pack]

lemma multDigit {u v j : α → ℕ} (a : FinT Γ u) (b : Fast Γ v) (s : FinT Γ j) :
    KeyT Γ (fun x => digitAt (j x) (multiplier 256 ^ (u x) * v x)) := by
  let m := (multiplier 256).toNat
  have hm : (m:ℤ) = multiplier 256 := Int.toNat_of_nonneg (multiplier_pos _).le
  apply ((((Fast.num m).power a.val a.small).mul b).bit s.val s.small).congr
  intro x; rw [←digitTest,Int.natCast_mul,Int.natCast_pow,hm]

end
end PriceTime
