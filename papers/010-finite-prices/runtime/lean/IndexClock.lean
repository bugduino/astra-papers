import Scan
import Study010
namespace PriceTime
open Astra Astra.Finite
open Classical
noncomputable section
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {α : Type} {Γ : Ctx α} {a b : α → ℕ} {P Q : α → Prop}

def Test (Γ : Ctx α) (P : α → Prop) : Prop :=
  Fast Γ (fun x => if P x then 1 else 0)

lemma Fast.le (ha : Fast Γ a) (hb : Fast Γ b) :
    Test Γ (fun x => a x ≤ b x) := by
  refine (Fast.bin .leq ha hb).congr ?_
  intro x; simp [Op.apply]
lemma Test.and (h : Test Γ P) (g : Test Γ Q) :
    Test Γ (fun x => P x ∧ Q x) := by
  unfold Test at *
  apply (h.mul g).congr
  intro x; by_cases u : P x <;> by_cases v : Q x <;> simp [u,v]

lemma Fast.search (u : Fast Γ a) (s : Small Γ a) (f : α → ℕ → Prop)
    [∀ x, DecidablePred (f x)]
    (h : Test (push Γ a) (fun z => f z.1 z.2.val)) :
    Fast Γ (fun x => Nat.findGreatest (f x) (a x)) := by
  apply u.last s f
  unfold Test at h
  apply h.congr
  intro x; by_cases hx : f x.1 x.2.val <;> simp [hx]

lemma Fast.cnf (ha : Fast Γ a) : Fast Γ (fun x => CNF.width (a x)) := by
  apply (Fast.bin .choose ha (ha.log.add (.num 1))).congr
  intro x; simp [Op.apply,CNF.width]

lemma Fast.dist (ha : Fast Γ a) (sa : Small Γ a) :
    Fast Γ (fun x => Fixed.dist (a x)) :=
  ((Fast.num 2).power ((Fast.num 84).mul ha) ((Small.num 84).mul sa)).mul (.num Fixed.units)
lemma Fast.tableSize (ha : Fast Γ a) (sa : Small Γ a) :
    Fast Γ (fun x => Cubic.M (a x)) :=
  (Fast.num (2^600)).mul (((Fast.num 2).power (((Fast.num 28).mul ha).add (.num 4840))
      (((Small.num 28).mul sa).add (.num 4840))).pow 3)

def unary : Ctx ℕ := ⟨id,fun n => [n]⟩
lemma input : Fast unary id := Fast.arg 0 (fun _ => rfl) (Small.size unary).widths
lemma lengthSmall : Small unary id := Small.size unary

theorem tableIndex : Fast unary Cubic.index := by
  apply input.search lengthSmall (fun L i => 4096*Cubic.M i ≤ L)
  have v := lengthSmall.counter
  exact ((Fast.num 4096).mul ((Fast.counter lengthSmall).tableSize v)).le
    (Fast.arg 1 (fun _ => rfl) (lengthSmall.lift _).widths)
theorem depthIndex : Fast unary Fixed.index := by
  apply input.search lengthSmall (fun L i => Fixed.factor L * Fixed.dist i ≤ L)
  have u : Fast (push unary id) (fun z => z.1) :=
    Fast.arg 1 (fun _ => rfl) (lengthSmall.lift _).widths
  have f : Fast (push unary id) (fun z => Fixed.factor z.1) :=
    (Fast.num (2^180)).mul ((u.cnf.add (.num 1)).add (((Fast.num 4).mul u).cnf))
  exact (f.mul ((Fast.counter lengthSmall).dist lengthSmall.counter)).le u

/-- Replace the exponentially long inner search, even on rejected candidates.
    When no positive index fits, both expressions return zero. -/
theorem inverse (y : ℕ) :
    Nat.findGreatest (fun j => Fixed.M j ≤ y) y = (Nat.log 2 y - 15120)/84 := by
  have h (j : ℕ) : Fixed.M j = 2^(84*j+15120) := by
    unfold Fixed.M Fixed.dist Fixed.units
    rw [←pow_add,←pow_add]
    exact congrArg (fun z : ℕ => (2 : ℕ)^z) (by omega : 134 + (84*j + 14986) = 84*j+15120)
  rw [Nat.findGreatest_eq_iff]
  have hl := Nat.log_le_self 2 y
  refine ⟨by omega,?_,?_⟩
  · intro hn
    rw [h]
    exact Nat.pow_le_of_le_log (by omega) (by omega)
  · intro j hj _ hv
    rw [h] at hv
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hv
    omega

lemma Fast.bn (u : Fast Γ a) (v : Small Γ a) : Fast Γ (fun x => Bank.n (a x)) :=
  (Fast.num 3).power ((Fast.num 504).mul u) ((Small.num 504).mul v)
lemma Fast.bv (u : Fast Γ a) (v : Small Γ a) : Fast Γ (fun x => Bank.v (a x)) :=
  (Fast.num 4).power ((Fast.num 504).mul u) ((Small.num 504).mul v)
lemma Fast.bs (u : Fast Γ a) (v : Small Γ a) : Fast Γ (fun x => Bank.s (a x)) :=
  ((u.pow 8).mul ((u.bn v).pow 2)).mul (u.bv v)
lemma Fast.ix (u : Fast Γ a) (v : Small Γ a) : Fast Γ (fun x => Packed.ix (a x)) :=
  (((((Fast.num (2^600)).mul (u.bs v)).log).sub (.num 15120)).div (.num 84)).congr
    fun _ => (inverse _).symm
lemma Fast.ixSmall (u : Fast Γ a) (v : Small Γ a) : Small Γ (fun x => Packed.ix (a x)) := by
  apply ((Fast.num (2^600)).mul (u.bs v)).bits.mono
  intro x
  unfold Packed.ix
  rw [inverse]
  unfold width
  omega
lemma Fast.satSize (u : Fast Γ a) (v : Small Γ a) : Fast Γ (fun x => Packed.M (a x)) :=
  (Fast.num (2^134)).mul ((u.ix v).dist (u.ixSmall v))

lemma Fast.work (u : Fast Γ a) : Fast Γ (fun x => Cert.work (a x)) :=
  let z := (Fast.num 1).add ((Fast.num 40).mul u)
  (u.add (u.mul ((Fast.num 2).mul z))).add z

lemma Fast.tensor (u : Fast Γ a) (v : Small Γ a) (w : Fast Γ b) (r : ℕ) :
    Fast Γ (fun x => Cert.tensorCost (a x) r (b x)) :=
  ((((Fast.num 2).mul u).add (.num 1)).mul ((Fast.num r).power u v)).mul
    (w.add ((Fast.num r).mul w.work))

lemma Fast.cost (u : Fast Γ a) (v : Small Γ a) (C : ℕ) :
    Fast Γ (fun x => Packed.total C (a x)) := by
  have q : Fast Γ (fun x => Fintype.card (Packed.Root (a x))) := by
    apply ((Fast.num (30*2^123)).mul ((u.ix v).dist (u.ixSmall v))).congr
    exact fun _ => (Fixed.number _).symm
  have l := (Fast.num 2).mul (u.bv v)
  have k := (u.pow 4).mul (u.bn v)
  have t := ((Fast.num (2^626)).mul (u.pow 9)).mul ((u.bn v).pow 2)
  have f := ((Fast.num (2^628)).mul (u.pow 5)).mul (u.bn v)
  have out := (Fast.num (2^20)).mul (u.bn v)
  have w := (Fast.num (2^22+200*C)).mul u
  have D := (Fast.num 200).mul u
  have d := (Fast.num 2).mul ((((Fast.num 504).mul u).add (.num 40)).add ((Fast.num 4).mul u.cnf))
  have small : Small Γ (fun x => CNF.width (a x)) := by
    apply u.bits.mono
    intro x; unfold CNF.width width; split <;> omega
  have sd := (Small.num 2).mul ((((Small.num 504).mul v).add (.num 40)).add ((Small.num 4).mul small))
  have fold := ((t.mul (w.add w.work)).add
    (w.add (D.tensor ((Small.num 200).mul v) w 512))).add
      ((f.mul ((Fast.num 2).mul k)).mul w.work)
  have batch := (l.mul fold).add (f.mul (w.add (d.tensor sd w 4)))
  exact ((q.mul (.num groupCost)).add batch).add
    ((q.mul (.num 15)).add ((f.mul (l.mul out)).mul w))

lemma Fast.need (u : Fast Γ a) (v : Fast Γ b) :
    Fast Γ (fun x => CNF.need (a x) (b x)) :=
  (u.cnf.add u.cnf).add (v.mul ((Fast.num 3).mul ((Fast.num 1).add (((Fast.num 4).mul u).cnf))))

theorem satIndex (C : ℕ) : Fast unary (Packed.index C) := by
  have n := (Fast.num 2).mul input
  have hn := (Small.num 2).mul lengthSmall
  apply n.search hn (Packed.Fits C)
  have i := Fast.counter hn
  have v := hn.counter
  have l : Fast (push unary (fun x => 2 * id x)) (fun z => z.1) :=
    Fast.arg 1 (fun _ => rfl) (lengthSmall.lift _).widths
  have a := (Fast.num (2^100)).le i
  have b := (Fast.num 1).le l
  have c := ((i.satSize v).add ((Fast.num 3).mul (i.cost v C))).le ((Fast.num 2).mul l)
  have d := ((Fast.num 2).mul (l.need (i.cost v C))).le l
  exact a.and (b.and (c.and d))

#print axioms tableIndex
#print axioms depthIndex
#print axioms satIndex
end
end PriceTime
