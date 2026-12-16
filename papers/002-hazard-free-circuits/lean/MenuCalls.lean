import ScanOutput

/-! Charge the probes at the point of use, including a constant
answer, where no old-state key needs to be retrieved. -/
namespace Hazard.Build.Costed.Reads
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan
variable {n k b m d : ℕ} {I C U V T : Type}

structure Reader (I C U V : Type) where
  color : C → I → Job Color
  answer : C → I → Color → U → U → V → V → Job (Bool ⊕ C)

structure Correct (r : Reader I C U V) (p : Plan I C U V) (d : ℕ) : Prop where
  color : ∀ c i, (r.color c i).out = p.color c i ∧ (r.color c i).cost ≤ d
  answer : ∀ c i o x y a t,
    (r.answer c i o x y a t).out = p.resolve c i o x y a t ∧ (r.answer c i o x y a t).cost ≤ d

section
attribute [local instance] pairReports
variable [DecidableEq I] [DecidableEq C] [DecidableEq U] [DecidableEq V]

def fromRows (tests : Keys.Tests I C U V n b) (is : List I) (cs : List C) (us : List U) (vs : List V)
    (paint : C × I → Job Color) (ask : Transcript I C U V → Job (Bool ⊕ C)) :
    Reader I C U V :=
  let v := fill (cs ×ˢ is) paint
  let w := fill (allQueries is cs us vs) ask
  ⟨fun c i => tests.shade.search .U (c,i) v.out,
   fun c i o x y a t => tests.tuple.search (.inl false : Bool ⊕ C) (c,i,o,(x,y),a,t) w.out⟩

theorem rows_correct (tests : Keys.Tests I C U V n b) (is : List I) (cs : List C) (us : List U) (vs : List V) (start : C)
    (paint : C × I → Job Color) (ask : Transcript I C U V → Job (Bool ⊕ C))
    (hi : is.length ≤ n) (hc : cs.length ≤ palette b)
    (hu : us.length ≤ msgSlots b) (hv : vs.length ≤ msgSlots b) :
    Correct (fromRows tests is cs us vs paint ask) (cache is cs us vs start paint ask).out
      (probeTime n b) := by
  constructor
  · intro c i
    refine ⟨tests.shade.search_eq Color.U (c,i) _,(tests.shade.search_bound Color.U (c,i) (fill (cs ×ˢ is) paint).out).trans
      ((loop_le ?_ le_rfl).trans (Nat.le_add_right _ _))⟩
    simp only [fill,collect_eq,List.length_map,List.length_product]
    exact Nat.mul_le_mul hc hi
  · intro c i o x y a t
    let z : Transcript I C U V := (c,i,o,(x,y),a,t)
    let d := (.inl false : Bool ⊕ C)
    refine ⟨tests.tuple.search_eq d z _,(tests.tuple.search_bound d z
      (fill (allQueries is cs us vs) ask).out).trans
        ((loop_le ?_ le_rfl).trans (Nat.le_add_left _ _))⟩
    simp only [fill,collect_eq,List.length_map,query_len,queryNumber]
    gcongr
end

def Surcharge (v w : Bill I) (d : ℕ) := v.1 = w.1 ∧ v.2 ≤ w.2 + d

/-- Include the constructor for each binary template and the final constant. -/
def layer (b : Bool) (f : T → Bill I) : List T → Bill I
  | [] => (constant (!b),1)
  | j :: js =>
    let a := f j
    let r := layer b f js
    (binary b a.1 r.1,a.2+r.2+1)

def matrix (xs : List T) (f : T → T → Bill I) :=
  layer true (fun j => layer false (f j) xs) xs

theorem join (b : Bool) (f g : T → Bill I) (h : ∀ x, Surcharge (f x) (g x) d)
    (xs : List T) : Surcharge (layer b f xs) (joinBill b g xs) (layerFee xs.length d) := by
  induction xs with
  | nil => simp [Surcharge,layer,joinBill,layerFee]
  | cons x xs ih =>
    obtain ⟨e,l⟩ := h x
    obtain ⟨a,u⟩ := ih
    simp only [Surcharge,layer,joinBill,e,a,List.length_cons,layerFee,Nat.succ_mul] at *
    exact ⟨trivial,by omega⟩

theorem pairs (xs : List T) (f g : T → T → Bill I) (h : ∀ x y, Surcharge (f x y) (g x y) d) :
    Surcharge (matrix xs f) (pairBill xs g) (layerFee xs.length (layerFee xs.length d)) := by
  exact join true _ _ (fun x => join false _ _ (h x) _) _

variable {p : Plan I C U V} {r : Reader I C U V}

def resolve (r : Reader I C U V) (p : Plan I C U V)
    (old : C) (i : I) (owner : Color) (f : C → Bill I) :=
  matrix p.first fun x y => matrix p.second fun a t =>
    let q := r.answer old i owner x y a t
    let v := match q.out with
      | .inl b => (constant b,0)
      | .inr c => f c
    (v.1,v.2+q.cost+1)

theorem resolve_ok (h : Correct r p d)
    (old : C) (i : I) (owner : Color) (f : C → Bill I) :
    Surcharge (resolve r p old i owner f) (moveBill p old i owner f)
      (treeFee p.first.length p.second.length d) := by
  apply pairs
  intro x y
  apply pairs
  intro a t
  obtain ⟨eq,hq⟩ := h.answer old i owner x y a t
  simp only [eq]
  exact ⟨rfl,by rw [add_assoc]; exact Nat.add_le_add_left (Nat.succ_le_succ hq) _⟩

def shades (r : Reader I C U V) (block : I → Fin m) (z : Fin m → C) (i : I) :=
  r.color (z (block i)) i

def others [DecidableEq I] (xs : List I) (hash : Bool → I → Fin k) (j : Bool × Fin k)
    (c : I → Job Color) (i : I) : Job (List I) :=
  let v (a : I) := Job.mk
    (decide ((c a).out = paint j.1 ∧ hash j.1 a = j.2 ∧ a ≠ i)) (c a).cost
  select v xs

theorem others_ok [DecidableEq I] (h : Correct r p d) (xs : List I)
    (block : I → Fin m) (z : Fin m → C) (hash : Bool → I → Fin k) (i : I)
    (pos : 1 ≤ d) :
    let j := key hash (combine block p.color z) i
    let v := others xs hash j (shades r block z) i
    v.out = rest xs hash (combine block p.color z) i ∧ v.cost ≤ 4*xs.length*d + 1 := by
  constructor
  · simp only [others,select_eq,shades,fun c a => (h.color c a).1,rest,combine]
  · have L : loop xs.length d ≤ 4*xs.length*d+1 := by
      unfold loop
      rw [mul_comm 4,mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    exact (select_le _ _ _ (fun a _ => (h.color (z (block a)) a).2)).trans L

end Hazard.Build.Costed.Reads
