import BitTables

/-!
One budget for setup, modulus selection and three field operations.
The two inputs to budget are degree and number of words. No exponent in
the budget depends on either parameter. For the selected degree these
two inputs are at most 2u and 4u, respectively.
-/
namespace Hazard.Build.BinaryField.Scan

def red (d n : ℕ) := loop (n*n) (passTime d)+1
def inverse (d n : ℕ) := loop n (d+2+red d n+loop (d+1) (2*(d+2)+1)+2)+1
def budget (d n : ℕ) := tableTime d n+searchTime d n+red d n+red d n+inverse d n

theorem monotone {d e n m : ℕ} (a : d ≤ e) (b : n ≤ m) : budget d n ≤ budget e m := by
  unfold budget tableTime searchTime checkTime testTime prodTime posTime inverse red
    passTime perBit conv loop
  repeat' first | exact le_rfl | assumption | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem charge (d : ℕ) (f x y : Word d) :
    (prepare d).cost + (choose d).cost + (add d (row f) (row x) (row y)).cost +
      (mul d (row f) (row x) (row y)).cost + (inv d (row f) (row x)).cost ≤
        budget d (count d) :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (prepared d).2 (search_bound d)) (add_bound f x y))
    (times_bound f x y)) (inv_bound f x)

theorem sizes (u : ℕ) (h : 0 < u) : width u ≤ 2*u ∧ count (width u) ≤ 4*u := by
  have a := (interval h).2
  have b := Nat.lt_two_pow_self (n:=width u)
  rw [count,pow_succ]
  omega

/-- Each reference to a field element is to its coefficient list. Both
results and the chosen modulus agree bit for bit with the field used by
the compiler. Setup is charged once, including all quotient pairs.
The clock here measures the scans on the row tables, not a translation
of the complete circuit construction to a Turing machine. -/
theorem field_clock (u : ℕ) (hu : 0 < u) :
    let m := Elem.modulus u
    (prepare m.d).out = (Rows m.d,pairs m.d) ∧
    (choose m.d).out = some (row m.f) ∧
    ∀ x y : Elem m,
      let a := add m.d (row m.f) (row x.raw) (row y.raw)
      let b := mul m.d (row m.f) (row x.raw) (row y.raw)
      let c := inv m.d (row m.f) (row x.raw)
      a.out = row (x+y).raw ∧ b.out = row (x*y).raw ∧ c.out = row (x⁻¹).raw ∧
      (prepare m.d).cost + (choose m.d).cost + a.cost + b.cost + c.cost ≤ budget (2*u) (4*u) := by
  let m := Elem.modulus u
  refine ⟨(prepared m.d).1,?_,?_⟩
  · have hs : search m.d = some m.f := (Option.some_get _).symm
    rw [choose_eq,hs]
    rfl
  · intro x y
    obtain ⟨da,na⟩ := sizes u hu
    exact ⟨add_eq _ _ _,times_eq _ _ _,inv_eq _ _,
      (charge m.d m.f x.raw y.raw).trans (monotone da na)⟩

#guard (choose 3).out == some [1,0,1,1]
#guard (inv 2 [1,1,1] [0,1,0]).out == [1,1,0]
#guard (inv 2 [1,1,1] [0,0,0]).out == [0,0,0]
#print axioms field_clock

end Hazard.Build.BinaryField.Scan
