import StackForms
import CheckCode

/-!
Run the witness tests on binary stacks and unary counters. The input
and the entire coin string start on separate stacks. Even the temporary
copies made to supply independent subroutines are charged. The program
is chosen before the input length, instance and random bits.
-/
namespace Study003.Stacks
open Tape Bounded Uniform Representation Gates Fast

theorem header : Fast orderSize := by
  let f := fun n : ℕ => fun b : Bool => if b then n+1 else 0
  have hf (b : Bool) : Fast (fun x => f x b) := by
    cases b
    · exact const zero
    · exact inc
  have loop := simpleScan f hf 1 (by intro n b; cases b <;> simp [f])
  have H (bs : Bits) : bs.reverse.foldl f 0 = orderSize bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.reverse_cons,List.foldl_append,ih]
      cases b <;> simp [orderSize,f,List.takeWhile]
  exact (rev.trans ((supply zero).trans loop)).cast H

abbrev Input := Bits × Bits
abbrev State := Input × Bits

def data (t : State) : Data := ⟨t.1.1,t.1.2,t.2,orderSize t.1.1⟩

theorem frame : Access data (fun _ => []) := by
  refine ⟨?_,first.trans (first.trans header),?_⟩
  · intro b
    cases b
    · exact first.trans first
    · exact first.trans second
    · exact second
  · intro i
    simpa using (const (A:=State) zero)

theorem fill (f : Form) : Fast (fun t => (Code.fill f (data t)).bits) := by
  exact (frame.dim.tabulate (frame.extend.form f)).cast fun t => by
    simp [Code.fill,List.map_ofFn,Function.comp_def]

def update (c : Code) (t : State) : State :=
  (t.1,(Code.fill c.next (data t)).bits)

theorem update_loop (c : Code) :
    Fast (fun t : ℕ × State => (update c)^[t.1] t.2) := by
  have step : Fast (update c) := first.pair (fill c.next)
  apply step.count (Poly.id.add Poly.id)
  rintro n ⟨⟨xs,w⟩,a⟩
  have h (j : ℕ) (u : Bits) : ((update c)^[j] ((xs,w),u)).1 = (xs,w) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih
  cases n with
  | zero => simp
  | succ j =>
    rw [Function.iterate_succ_apply']
    simp only [update,szP,szL,Code.size_fill,data]
    change size (((update c)^[j] ((xs,w),a)).1) +
      orderSize (((update c)^[j] ((xs,w),a)).1.1) ≤ _
    rw [h]
    simp only [szP,szL]
    have := orderSize_le xs
    omega

def start (c : Code) (v : Input) : State :=
  (v,(Code.fill c.start (Code.prepare v.1 v.2)).bits)

theorem iterations (c : Code) (v : Input) (n : ℕ) :
    (update c)^[n] (start c v) = (v,(c.rounds (Code.prepare v.1 v.2) n).bits) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    rfl

theorem execute (c : Code) :
    Fast (fun v : Input => (c.execute v.1 v.2).value) := by
  have init : Fast (start c) := same.pair ((supply nil).trans (fill c.start))
  apply (((first.trans header).pair init).trans
    ((update_loop c).trans (frame.form c.answer))).cast
  intro v
  rw [iterations]
  rfl

theorem play (c : CoinCode) : Fast (fun v : Input => (c.play v.1 v.2).value) := by
  have clear : Fast (fun x : Input => (x.1,x.2.tail)) := same.par pop
  have choose := (second.trans head).cond (clear.trans (execute c.positive))
    (clear.trans (execute c.negative)).flip
  have z := (second.trans (len.trans empty)).cond (const (flag false))
    choose
  apply z.cast
  rintro ⟨xs,(_|⟨b,w⟩)⟩
  · rfl
  · cases b <;> rfl

/-- The order and leaf tests use one machine each, with the same coin
count for both comparison modes. Clock is measured in pops, pushes,
control, wiring and one step per symbol discarded by a terminal read. -/
theorem verifier (t : Test) :
    Poly Language.coins ∧
    ∃ (o : Op Input Bool) (p : ℕ → ℕ), Poly p ∧
      (∀ xs w : Bits, w.length = Language.coins xs.length →
        (o.run (xs,w)).2 ≤ p xs.length) ∧
      (∀ xs w : Bits, (o.run (xs,w)).1 = ((coinsFor t).play xs w).value) ∧
      ∀ (mode : Language.Mode) (xs : Bits),
        Language.yes t mode xs ↔ Language.compare mode
          (2 * Fintype.card {u : Env (Language.coins xs.length) //
            (o.run (xs,List.ofFn u)).1 = true}) (2^Language.coins xs.length) := by
  obtain ⟨o,p,hp,_,h⟩ := play (coinsFor t)
  refine ⟨Language.poly_coins,o,_,substPoly hp (Poly.id.add Language.poly_coins),?_,
    fun xs w => (h (xs,w)).1,?_⟩
  · intro xs w hw
    simpa only [szP,szL,hw] using (h (xs,w)).2.1
  · intro mode xs
    have e : Fintype.card {u : Env (Language.coins xs.length) //
        (o.run (xs,List.ofFn u)).1 = true} = Language.votes t xs := by
      apply Fintype.card_congr
      exact (Equiv.refl _).subtypeEquiv (fun u => by
        exact iff_of_eq (congrArg (· = true) ((h (xs,List.ofFn u)).1.trans (coins_eq xs t u))))
    rw [e]
    exact Language.majority t mode xs

#print axioms execute
#print axioms play
#print axioms verifier

end Study003.Stacks
