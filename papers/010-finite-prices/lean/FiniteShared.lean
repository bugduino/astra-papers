import TestLaw
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I D C : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype D]
    {l : Tape (Option J) (V J)} {T d k ell g R h n : ℕ}

variable (L : Scheme I J D C)

def budgetRate (m d c g k ell h : ℕ) :=
  totalLarge m d c g k ell h / ((m:ℝ)^d * 2^m)

theorem clean_rate [Nonempty I]
    (far : Apart (nullspace L.H) h) (rob : Robust (nullspace L.H) g ell R h)
    (cost : ell * R ≤ g) (hn : 0 < g) (p : 0 < ell) (size : h ≤ Fintype.card I)
    (ord : Ordered l) (budget : l.length ≤ k)
    (f : Family J) (wf : Wire l f) (hp : 0 < T) (d : ℕ) :
    Rate (fun z : Sample I D T d => ¬BadRoot L l z ∧ ¬BadStep L l z ∧ Answer L f z)
      (budgetRate (Fintype.card I) d (Fintype.card C) g k ell h) := by
  refine by_right (fun rest => ?_)
  let b := rest.1
  let e := rest.2.1
  let w := rest.2.2
  unfold Rate budgetRate
  rw [show (Fintype.card (Play I d) : ℝ) =
    (Fintype.card I : ℝ)^d * 2^(Fintype.card I) by
      simp [Play,Fintype.card_prod,Fintype.card_fun],
    mul_div_cancel₀ _ (by have := Fintype.card_pos (α:=I); positivity)]
  refine realized L.ix L.inj L.report L.H far rob cost hn p size ord budget
    f wf hp (center L b) e w _ ?_ ?_ ?_
  · intro a y z
    exact of_not_not z.1
  · intro a y z j
    exact of_not_not (fun o => z.2.1 ⟨j,o⟩)
  · intro a y z
    exact z.2.2

def bound (m d c g n k ell h T : ℕ) (E : ℝ) :=
  loss n k T + (d*loss n k T + (2^k*((2*E+1)/T) + budgetRate m d c g k ell h))

/-- The probability is uniform on the full product of seeds. All seed
sets, reports and price rules precede the choice of circuit. -/
theorem finite_shared [Nonempty I]
    (far : Apart (nullspace L.H) h) (rob : Robust (nullspace L.H) g ell R h)
    (cost : ell * R ≤ g) (hn : 0 < g) (p : 0 < ell) (size : h ≤ Fintype.card I)
    {F : Finset (V J)} (hb : Binary F) {opt : Fn J} (hs : Supports F opt)
    (ex : Exposes L F opt T d) (hp : 0 < T)
    {K E : ℝ} (hk : 1 ≤ K) (ep : 0 ≤ E) (err : 2^n+lg K+lg F.card ≤ E)
    {A : Set (Fn J)} {r : Fn J} (circuit : Shared J n k A) (out : r ∈ A) :
    Rate (fun z : Sample I D T d => Success F r K (point L z))
      (bound (Fintype.card I) d (Fintype.card C) g n k ell h T E) := by
  obtain ⟨l,c⟩ := compile circuit
  obtain ⟨f,w,tr⟩ := c.out r out
  have a := first_error L (capped c.ord c.bound c.length.le) c.bound (c.length.le.trans (Nat.lt_two_pow_self (n:=k)).le) hp d
  have b := step_error L (capped c.ord c.bound c.length.le) c.bound (c.length.le.trans (Nat.lt_two_pow_self (n:=k)).le) hp d
  have e := final_error L hb hs ex (integral_cover c.ord w tr.reg c.length.le) tr hp hk ep err
  have q := clean_rate L far rob cost hn p size c.ord c.length.le f w hp d
  let P (z : Sample I D T d) := Success F r K (point L z)
  have last := Rate.union (P:=fun z => P z ∧ ¬BadRoot L l z ∧ ¬BadStep L l z)
    (fun z u => by by_cases u1 : Answer L f z
                   · exact .inr ⟨u.2.1,u.2.2,u1⟩
                   · exact .inl ⟨u.1,u1⟩) e q
  have rest := Rate.union (P:=fun z => P z ∧ ¬BadRoot L l z)
    (fun z u => or_iff_not_imp_left.mpr fun h => ⟨u.1,u.2,h⟩) b last
  exact Rate.union (P:=P) (fun z u => or_iff_not_imp_left.mpr fun h => ⟨u,h⟩) a rest

#print axioms finite_shared
end
end Astra.Finite
