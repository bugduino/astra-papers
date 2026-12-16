import GateOutput
import BitClock

/-! Arithmetic expressions for the public tests. Constants are field
inputs. At each internal node the bit implementation acts on lists of
coefficients. In characteristic two subtraction is addition. -/
namespace Hazard.Build.Resolver
open BinaryField BinaryField.Scan

inductive Expr (K : Type) where
  | val : K → Expr K
  | add : Expr K → Expr K → Expr K
  | sub : Expr K → Expr K → Expr K
  | mul : Expr K → Expr K → Expr K
  | inv : Expr K → Expr K

namespace Expr
variable {K : Type}

def size : Expr K → ℕ
  | .val _ => 1
  | .add x y | .sub x y | .mul x y => size x + size y + 1
  | .inv x => size x + 1

def eval [Field K] : Expr K → K
  | .val x => x
  | .add x y => eval x + eval y
  | .sub x y => eval x - eval y
  | .mul x y => eval x * eval y
  | .inv x => (eval x)⁻¹

def combine (f : Row → Row → Job Row) (x y : Job Row) :=
  let z := f x.out y.out
  (⟨z.out,x.cost+y.cost+z.cost+1⟩ : Job Row)

def unary (f : Row → Job Row) (x : Job Row) :=
  let z := f x.out
  (⟨z.out,x.cost+z.cost+1⟩ : Job Row)

def run {m : Modulus} : Expr (Elem m) → Job Row
  | .val x => ⟨row x.raw,m.d+1⟩
  | .add x y | .sub x y => combine (Scan.add m.d (row m.f)) (run x) (run y)
  | .mul x y => combine (Scan.mul m.d (row m.f)) (run x) (run y)
  | .inv x => unary (Scan.inv m.d (row m.f)) (run x)

variable {m : Modulus}

theorem run_eq (e : Expr (Elem m)) : e.run.out = row e.eval.raw := by
  induction e with
  | val => rfl
  | add x y h g =>
    simp only [run,combine,h,g,eval]
    exact add_eq _ _ _
  | sub x y h g =>
    simp only [run,combine,h,g,eval,sub_eq_add_neg]
    exact add_eq _ _ _
  | mul x y h g =>
    simp only [run,combine,h,g,eval]
    exact times_eq _ _ _
  | inv x h =>
    simp only [run,unary,h,eval]
    exact inv_eq _ _

def price (d : ℕ) : ℕ := Scan.budget d (count d) + d + 2

theorem run_bound (e : Expr (Elem m)) : e.run.cost ≤ e.size * price m.d := by
  have H (x y : Expr (Elem m)) := charge m.d m.f x.eval.raw y.eval.raw
  induction e with
  | val => simp only [run,size,price,one_mul]; omega
  | add x y h g | sub x y h g | mul x y h g =>
    have bound := H x y
    simp only [run,combine,run_eq,size,add_mul,one_mul]
    unfold price at *
    omega
  | inv x h =>
    have bound := H x x
    simp only [run,unary,run_eq,size,add_mul,one_mul]
    unfold price at *
    omega

#print axioms run_eq
#print axioms run_bound
end Expr

end Hazard.Build.Resolver
