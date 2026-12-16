import PairOrder
import LayoutTokens

/-! Write two complete matrices, with a new vertex at index zero in
each. A common numbering is convenient here. The decision problem
places no agreement condition on the two numberings. -/
namespace Study003.Paired
open Representation Stacks Stacks.Layout Stacks.Fast
variable {A : Type} [Size A] [Wire A]
  {n : A → ℕ} {e : A → Bool → ℕ → ℕ → Bool}

def payloadAt (m : ℕ) (g : Bool → ℕ → ℕ → Bool) (i : ℕ) :=
  if i < m*m then lookup m (g false) i else lookup m (g true) (i-m*m)

def packBoth (m : ℕ) (g : Bool → ℕ → ℕ → Bool) :=
  List.replicate m true ++ false ::
    List.ofFn (fun i : Fin (m*m+m*m) => payloadAt m g i.val)

theorem size_both (m : ℕ) (g : Bool → ℕ → ℕ → Bool) :
    orderSize (packBoth m g) = m ∧ (packBoth m g).length = amount m := by
  simp [orderSize,packBoth,List.takeWhile_append,List.takeWhile_replicate,
    List.takeWhile_cons,amount]
  omega

theorem read_both (m : ℕ) (g : Bool → ℕ → ℕ → Bool) (b : Bool) (i j : Fin m) :
    cell (packBoth m g) b i j = g b i.val j.val := by
  have H : j.val+m*i.val < m*m := (finProdFinEquiv (i,j)).isLt
  have L (v : List Bool) : (List.replicate m true ++ false :: v).drop (m+1) = v := by
    simpa using List.drop_append (l₁ := List.replicate m true) (l₂ := false :: v) 1
  rw [cell,packBoth,← List.getElem?_drop,L,List.getElem?_ofFn]
  cases b
  · simp only [Bool.false_eq_true,if_false,zero_add]
    rw [dif_pos (by omega)]
    exact (if_pos H).trans (lookup_eq _ i j)
  · simp only [if_true]
    rw [dif_pos (by omega)]
    simp only [Option.getD_some,payloadAt,if_neg (by omega : ¬ m*m+(j.val+m*i.val) < m*m),
      Nat.add_sub_cancel_left,lookup_eq]

theorem pack_fast (hn : Fast n)
    (he : ∀ b, Fast (fun z : (A × ℕ) × ℕ => e z.1.1 b z.1.2 z.2)) :
    Fast (fun a => packBoth (n a) (e a)) := by
  have s := hn.times hn
  have d : Fast (fun z : A × ℕ => n z.1*n z.1) := first.trans s
  have i : Fast (fun z : A × ℕ => z.2) := second
  have h : Fast (fun z : A × ℕ => payloadAt (n z.1) (e z.1) z.2) :=
    ((i.lt d).cond (finder (e:=fun a => e a false) hn (he false))
      ((first.pair (i.minus d)).trans (finder (e:=fun a => e a true) hn (he true)))).cast fun _ => by simp [payloadAt]
  exact (hn.pair (((s.plus s).tabulate h).trans (push false))).trans prepend

def addLeaf (xs : Bits) (b : Bool) (i j : ℕ) :=
  let d := orderSize xs
  let k := j-1
  let atZero := d*d+(if b then d+k else k)
  let pos := if i=0 then atZero else k+d*(i-1)
  if j=0 then false else xs[d+1+pos]?.getD false

def both (xs : Bits) := packBoth (orderSize xs+1) (addLeaf xs)

theorem add_fast (b : Bool) :
    Fast (fun z : (Bits × ℕ) × ℕ => addLeaf z.1.1 b z.1.2 z.2) := by
  have x : Fast (fun z : (Bits × ℕ) × ℕ => z.1.1) := first.trans first
  have i : Fast (fun z : (Bits × ℕ) × ℕ => z.1.2) := first.trans second
  have j : Fast (fun z : (Bits × ℕ) × ℕ => z.2) := second
  have d := x.trans header
  have k := j.trans dec
  have u : Fast (fun z : (Bits × ℕ) × ℕ =>
      if b then orderSize z.1.1+(z.2-1) else z.2-1) := by
    cases b
    · exact k
    · exact d.plus k
  have addr := (i.trans empty).cond ((d.times d).plus u) (k.plus (d.times (i.trans dec)))
  exact ((j.trans empty).cond (const (flag false))
    ((x.pair ((d.trans inc).plus addr)).trans index)).cast fun _ => by simp [addLeaf]

theorem both_fast : Fast both :=
  pack_fast (n:=fun x => orderSize x+1) (e:=addLeaf) (header.trans inc) add_fast

theorem inserted (xs : Bits) (b : Bool) (i j : Fin (orderSize xs+1)) :
    cell (both xs) b i j = Uniform.below xs b i j := by
  rw [both,read_both]
  rcases i with ⟨_|i,hi⟩ <;> rcases j with ⟨_|j,hj⟩ <;>
    simp [addLeaf,Uniform.below,Uniform.marked,Uniform.edge]

end Study003.Paired
