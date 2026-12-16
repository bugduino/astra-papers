import LayoutPrefix

/-! Compute the entire ticket schedule by independent scans of source
rows. The same offsets apply to both passes through the schedule. -/
namespace Study003.Stacks.Layout
open Fast Graph Emit
open Emit.Stream (Phase)
variable {ι : Type}

def getRow (s : ι) (xs : List (Emit.Row ι)) (i : ℕ) :=
  xs[i]?.getD (.one ⟨s,true⟩)

def batch (s : ι) (b : Phase) (j a p : ℕ) (xs : List (Emit.Row ι)) (i : ℕ) :=
  (runPart b (p + prefixCost delta xs i)
    ((getRow s xs i).expand (j+i) (a + prefixCost Emit.Row.used xs i)))

theorem batch_bound (s : ι) (b : Phase) (j a p : ℕ) (xs : List (Emit.Row ι)) (i : ℕ) :
    (batch s b j a p xs i).length ≤ 126 :=
  (run_bound ..).trans (Nat.mul_le_mul_left 18 (Emit.Stream.expand_bound ..).1)

theorem batch_succ (s : ι) (b : Phase) (j a p : ℕ) (r : Emit.Row ι)
    (xs : List (Emit.Row ι)) (i : ℕ) :
    batch s b j a p (r :: xs) (i+1) =
      batch s b (j+1) (a+r.used) (p+delta r) xs i := by
  simp only [batch,getRow,List.getElem?_cons_succ,prefix_succ,Nat.add_assoc]
  rw [Nat.add_comm i 1]

theorem plan_cost (j a : ℕ) (xs : List (Emit.Row ι)) :
    ((plan j a xs).map Ticket.steps).sum = prefixCost delta xs xs.length := by
  induction xs generalizing j a with
  | nil => simp [plan,prefixCost]
  | cons r rs ih =>
    rw [plan,List.map_append,List.sum_append,ih,delta_eq,List.length_cons,prefix_succ]

theorem batches_run (s : ι) (b : Phase) (j a p : ℕ) (xs : List (Emit.Row ι)) :
    ((List.range xs.length).map (batch s b j a p xs)).flatten =
      runPart b p (plan j a xs) := by
  induction xs generalizing j a p with
  | nil => simp [plan,runPart]
  | cons r rs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.flatten_cons]
    have e : batch s b j a p (r :: rs) ∘ Nat.succ =
        batch s b (j+1) (a+r.used) (p+delta r) rs := funext (batch_succ s b j a p r rs)
    rw [e,ih,plan,part_app,delta_eq]
    simp [batch,getRow,prefixCost]

variable {A : Type} [Size A] [Wire A] {n : A → ℕ}
  {s : ∀ a, Fin (n a)} {xs : ∀ a, List (Emit.Row (Fin (n a)))}

structure Source (s : ∀ a, Fin (n a)) (xs : ∀ a, List (Emit.Row (Fin (n a)))) : Prop where
  sign : Fast (fun x => (s x).val)
  len : Fast (fun x => (xs x).length)
  read : RowFast (fun z : A × ℕ => getRow (s z.1) (xs z.1) z.2)

theorem Source.offset (h : Source s xs) :
    Fast (fun z : A × ℕ => prefixCost delta (xs z.1) z.2) :=
  prefix_fast (xs:=xs) (w:=fun x => Emit.Row.one ⟨s x,true⟩) 18 (fun _ => delta_bound) h.len h.read.delta

theorem Source.base (h : Source s xs) :
    Fast (fun z : A × ℕ => prefixCost Emit.Row.used (xs z.1) z.2) :=
  prefix_fast (xs:=xs) (w:=fun x => Emit.Row.one ⟨s x,true⟩) 4
    (fun _ r => (Emit.Stream.expand_bound 0 0 r).2) h.len h.read.used

theorem Source.batch (h : Source s xs) (b : Phase) {d : A → Address} (hd : Fast d) :
    Sheet (fun z : A × ℕ => rename (Layout.batch (s z.1) b 0 0 0 (xs z.1) z.2))
      (fun z => d z.1) :=
  h.read.expand ((const zero).plus second) ((const zero).plus h.base)
    (first.trans hd) ((const zero).plus h.offset) b

theorem Source.pass (h : Source s xs) (b : Phase) {d : A → Address} (hd : Fast d) :
    Sheet (fun x => rename (runPart b 0 (plan 0 0 (xs x)))) d := by
  let v := fun x => (List.range (xs x).length).map
    (fun i => rename (Layout.batch (s x) b 0 0 0 (xs x) i))
  have L : Fast (fun x => (v x).length) :=
    h.len.cast fun x => by simp [v]
  have C : ∀ a, ∀ t ∈ v a, t.length ≤ 126 := by
    intro a t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    simpa only [rename,List.length_map] using batch_bound (s a) b 0 0 0 (xs a) i
  have B : Sheet (fun z : A × ℕ => (v z.1)[z.2]?.getD []) (fun z => d z.1) := by
    have H := Sheet.cond (second.lt (first.trans h.len)) (h.batch b hd) (Sheet.nil (first.trans hd))
    convert H using 1
    funext z
    rcases z with ⟨x,i⟩
    by_cases q : i < (xs x).length
    · have r : i < (List.range (xs x).length).length := by simpa using q
      simp [v,q,List.getElem?_map,List.getElem?_eq_getElem r]
    · have r : (List.range (xs x).length).length ≤ i := by simpa using le_of_not_gt q
      simp [v,q,List.getElem?_map,List.getElem?_eq_none r]
  have H := Sheet.flatten 126 C L hd B
  convert H using 1
  funext x
  dsimp only [v]
  rw [← batches_run (s x) b]
  simp [rename,List.map_flatten,Function.comp_def]

end Study003.Stacks.Layout
