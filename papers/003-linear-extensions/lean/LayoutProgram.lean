import LayoutBits

/-! Compile the address calculation, finite searches, header and payload
to the same register language as the membership machines. -/
namespace Study003.Stacks.Layout
open Fast
variable {A : Type} [Size A] [Wire A]
    {n : A → ℕ} {e : A → ℕ → ℕ → Bool} {x y : A → ℕ → Bool}

theorem search (hn : Fast n) {f : A × ℕ → Bool} (h : Fast f) :
    Fast (fun a => finds (n a) (fun i => f (a,i))) :=
  (hn.tabulate h).trans anyBits

theorem finder (hn : Fast n) (he : Fast (fun z : (A × ℕ) × ℕ => e z.1.1 z.1.2 z.2)) :
    Fast (fun v : A × ℕ => lookup (n v.1) (e v.1) v.2) := by
  let addr := fun z : ((A × ℕ) × ℕ) × ℕ =>
    decide (z.2+n z.1.1.1*z.1.2 = z.1.1.2) && e z.1.1.1 z.1.2 z.2
  have H : Fast addr := by
    have old : Fast (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.1) := first.trans first
    have r : Fast (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.2) := first.trans second
    have c : Fast (fun z : ((A × ℕ) × ℕ) × ℕ => z.2) := second
    have a := old.trans first
    exact ((c.plus ((a.trans hn).times r)).eq (old.trans second)).both
      (((a.pair r).pair c).trans he)
  exact search (first.trans hn) (search (first.trans (first.trans hn)) H)

theorem payload (hn : Fast n) (he : Fast (fun z : (A × ℕ) × ℕ => e z.1.1 z.1.2 z.2))
    (hx : Fast (fun z : A × ℕ => x z.1 z.2)) (hy : Fast (fun z : A × ℕ => y z.1 z.2)) :
    Fast (fun z : A × ℕ => body (n z.1) (e z.1) (x z.1) (y z.1) z.2) := by
  have d : Fast (fun z : A × ℕ => n z.1) := first.trans hn
  have i : Fast (fun z : A × ℕ => z.2) := second
  have area := d.times d
  have late := area.plus d
  exact ((i.lt area).cond (finder hn he)
    ((i.lt late).cond ((first.pair (i.minus area)).trans hx)
      ((first.pair (i.minus late)).trans hy))).cast fun z => by simp [body]

theorem prepend : Fast (fun z : ℕ × Bits => List.replicate z.1 true ++ z.2) := by
  refine ((push true).simpleCount 1 (by simp)).cast ?_
  rintro ⟨k,v⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,List.replicate_succ,List.cons_append]

theorem encode (hn : Fast n) (he : Fast (fun z : (A × ℕ) × ℕ => e z.1.1 z.1.2 z.2))
    (hx : Fast (fun z : A × ℕ => x z.1 z.2)) (hy : Fast (fun z : A × ℕ => y z.1 z.2)) :
    Fast (fun a => Representation.pack (n a) (contents (n a) (e a) (x a) (y a))) := by
  have H := payload (n:=n) (e:=e) (x:=x) (y:=y) hn he hx hy
  have h := ((hn.times hn).plus (hn.plus hn)).tabulate H
  have v := ((hn.pair (h.trans (push false))).trans prepend)
  apply v.cast
  intro a
  exact pack_eq (n a) (e a) (x a) (y a)

end Study003.Stacks.Layout
