import StackArith
import Bounded

/-!
Each syntactic quantifier adds one unary stack to the finite context.
The context length depends on the formula, never on a loop bound.
Tabulation appends the next bit using two reversals.
-/
namespace Study003.Stacks
open Tape Bounded Uniform
variable {A : Type} [Size A] [Wire A]
namespace Fast

theorem append : Fast (fun x : Bool × Bits => x.2 ++ [x.1]) := by
  have h (b : Bool) : Fast (fun s : Bits => s ++ [b]) :=
    (rev.trans ((push b).trans rev)).cast fun _ => by simp
  exact ((h true).branch (h false)).cast fun ⟨b,_⟩ => by cases b <;> rfl

theorem tabulate {n : A → ℕ} (h : Fast n) {f : A × ℕ → Bool} (k : Fast f) :
    Fast (fun x => List.ofFn (fun i : Fin (n x) => f (x,i.val))) := by
  let step := fun t : A × Bits => (t.1,t.2 ++ [f (t.1,t.2.length)])
  have st : Fast step := first.pair
    ((((same.par len).trans k).pair second).trans append)
  have loop := st.simpleCount 1 (by
    rintro ⟨a,b⟩
    simp [step,add_assoc])
  apply ((h.pair (supply nil)).trans (loop.trans second)).cast
  intro x
  have H (j : ℕ) : step^[j] (x,[]) = (x,List.ofFn (fun i : Fin j => f (x,i.val))) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [step,List.length_ofFn]
      rw [List.ofFn_succ',List.concat_eq_append]
      rfl
  exact congrArg Prod.snd (H _)

theorem allBits : Fast (fun bs : Bits => bs.all id) := by
  let f := fun a b : Bool => a && b
  have hf (b : Bool) : Fast (fun a => f a b) := same.both (const (flag b))
  have loop := simpleScan f hf 0 (by simp)
  have H (bs : Bits) (a : Bool) : bs.foldl f a = (a && bs.all id) := by
    induction bs generalizing a with
    | nil => simp
    | cons b bs ih =>
      rw [List.foldl_cons,ih]
      simp [f,Bool.and_assoc]
  exact ((supply (flag true)).trans loop).cast fun bs => by simp [H]

theorem anyBits : Fast (fun bs : Bits => bs.any id) := by
  let f := fun a b : Bool => a || b
  have hf (b : Bool) : Fast (fun a => f a b) := same.either (const (flag b))
  have loop := simpleScan f hf 0 (by simp)
  have H (bs : Bits) (a : Bool) : bs.foldl f a = (a || bs.any id) := by
    induction bs generalizing a with
    | nil => simp
    | cons b bs ih =>
      rw [List.foldl_cons,ih]
      simp [f,Bool.or_assoc]
  exact ((supply (flag false)).trans loop).cast fun bs => by simp [H]
end Fast

structure Access (d : A → Data) (s : A → Stack) : Prop where
  bank : ∀ b : Bank, Fast (fun x => b.bits (d x))
  dim : Fast (fun x => (d x).dim)
  reg : ∀ i : ℕ, Fast (fun x => ((s x)[i]?).getD 0)

namespace Access
variable {d : A → Data} {s : A → Stack}
open Fast

theorem extend (a : Access d s) :
    Access (fun t : A × ℕ => d t.1) (fun t => t.2 :: s t.1) := by
  refine ⟨fun b => first.trans (a.bank b), first.trans a.dim, ?_⟩
  intro i
  cases i with
  | zero => exact second
  | succ i => exact first.trans (a.reg i)

theorem span (a : Access d s) (r : Span) : Fast (fun x => r.size (d x)) := by
  cases r
  · exact a.dim
  · exact a.dim.trans inc
  · have h := (a.bank .input).trans (len.trans inc)
    exact h.times h

theorem term (a : Access d s) (u : Term) :
    Fast (fun x => u.read (d x) (s x)) := by
  induction u with
  | lit n => exact const (lit n)
  | reg i => exact a.reg i
  | len => exact (a.bank .input).trans Fast.len
  | dim => exact a.dim
  | add _ _ u v => exact u.plus v
  | sub _ _ u v => exact u.minus v
  | mul _ _ u v => exact u.times v

theorem form (a : Access d s) (u : Form) :
    Fast (fun x => (u.run (d x) (s x)).value) := by
  induction u generalizing A with
  | bit b t =>
    apply (((a.bank b).pair (a.term t)).trans index).cast
    intro x
    simp only [Form.run,(Run.seek_eq _ _).1]
  | eq i j => exact (a.term i).eq (a.term j)
  | lt i j => exact (a.term i).lt (a.term j)
  | neg _ u => exact (u a).flip
  | and _ _ u v => exact (u a).both (v a)
  | or _ _ u v => exact (u a).either (v a)
  | iffB _ _ u v => exact (u a).sameBit (v a)
  | imp _ _ u v => exact (u a).flip.either (v a)
  | all r _ u =>
    apply (((a.span r).tabulate (u a.extend)).trans allBits).cast
    intro x
    apply Bool.eq_iff_iff.mpr
    simp [Form.run,Run.every_eq,List.mem_ofFn]
  | ex r _ u =>
    apply (((a.span r).tabulate (u a.extend)).trans anyBits).cast
    intro x
    apply Bool.eq_iff_iff.mpr
    simp [Form.run,Run.some_eq,List.mem_ofFn]
end Access
#print axioms Access.form

end Study003.Stacks
