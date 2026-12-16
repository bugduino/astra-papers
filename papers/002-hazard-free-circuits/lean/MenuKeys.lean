import CachedRows
import GateOutput

/-! Eager equality tests for the nested keys used by the color and
answer tables. A vector comparison visits every component. -/
namespace Hazard.Build.Costed.Keys
open BinaryField BinaryField.Scan Recolor Packing
variable {A B I : Type} {a b n m : ℕ}

structure Test (A : Type) (cap : ℕ) where
  run : A → A → Job Bool
  ok : ∀ x y, (run x y).out = true ↔ x = y
  time : ∀ x y, (run x y).cost ≤ cap

def Test.pair (p : Test A a) (q : Test B b) : Test (A × B) (a+b+1) where
  run x y := two (· && ·) (p.run x.1 y.1) (q.run x.2 y.2)
  ok x y := by simp only [two,Bool.and_eq_true,p.ok,q.ok,Prod.ext_iff]
  time x y := Nat.succ_le_succ (Nat.add_le_add (p.time ..) (q.time ..))

def Test.opt (p : Test A a) : Test (Option A) (a+1) where
  run
    | none,none => ⟨true,1⟩
    | some x,some y => one id (p.run x y)
    | _,_ => ⟨false,1⟩
  ok x y := by cases x <;> cases y <;> simp [one,p.ok]
  time x y := by cases x <;> cases y <;> simp [one,p.time]

def Test.vector (is : List I) (full : ∀ i, i ∈ is) (le : is.length ≤ n)
    (p : Test A a) : Test (I → A) (loop n a) where
  run x y := every (fun i => p.run (x i) (y i)) is
  ok x y := by
    rw [every_eq,List.all_eq_true,funext_iff]
    simp only [p.ok,full,forall_const]
  time x y := (visit_le _ _ _ _ _ (fun _ _ => p.time ..)).trans (loop_le le le_rfl)

def Test.fixed (p : Test A a) (le : m ≤ n) : Test (Fin m → A) (loop n a) :=
  p.vector (List.finRange m) List.mem_finRange (List.length_finRange.le.trans le)

def numberTest (h : m ≤ n) : Test (Fin m) n where
  run x y := let t := Direct.Flat.tally x.val y.val; ⟨t.1,t.2⟩
  ok x y := (Direct.Flat.tally_spec x.val y.val).1.trans Fin.ext_iff.symm
  time x y := (Direct.Flat.tally_spec x.val y.val).2.trans (x.isLt.trans_le h)

def colorTest : Test Color 1 where
  run x y := ⟨decide (x=y),1⟩
  ok _ _ := decide_eq_true_iff
  time _ _ := le_rfl

def fieldCost (b : ℕ) :=
  let d := 2*(16*(b+1)^5)
  loop (d+1) (2*(d+2)+1)

def fieldTest (b : ℕ) : Test (Alphabet b) (fieldCost b) where
  run x y := equal _ (row x.raw) (row y.raw)
  ok x y := by
    rw [equal_eq,decide_eq_true_iff]
    constructor
    · cases x; cases y
      simp only
      intro h
      cases h
      rfl
    · rintro rfl; rfl
  time x y := by
    have H := (Scan.sizes (16*(b+1)^5) (by positivity)).1
    refine (equal_le x.raw y.raw).trans (loop_le ?_ ?_)
    · exact Nat.succ_le_succ H
    · exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right H _))

def shadeCost (n b : ℕ) := (loop (b+1) (fieldCost b) + 2^(17*(b+1)) + 1) + n + 1

def tupleCost (n b : ℕ) :=
  let v := loop (b+1) (fieldCost b)
  let c := v + 2^(17*(b+1)) + 1
  let u := loop (b+1) v
  let w := loop (b+1) (loop (2*(b+1)^3+1) (fieldCost b)+1)
  c + (n + (1 + ((u+u+1) + (w+w+1) + 1) + 1) + 1) + 1

structure Tests (I C U V : Type) (n b : ℕ) where
  shade : Test (C × I) (shadeCost n b)
  tuple : Test (Transcript I C U V) (tupleCost n b)

open Fast Public
def buildTests (n b : ℕ) {K D J : Type} (p : Test K (fieldCost b))
    (q : Test J (2^(17*(b+1)))) (ds : List D) (full : ∀ i, i ∈ ds) (le : ds.length ≤ b+1) :
    Tests (Fin n) ((D → K) × J) (Points D K b) (Fast.Report K b) n b :=
  let v := p.vector ds full le
  let c := v.pair q
  let u := v.fixed (Nat.le_succ b)
  let w := (p.fixed (show 2*(b+1)^3+1 ≤ 2*(b+1)^3+1 from le_rfl)).opt.fixed (Nat.le_succ b)
  let i := numberTest (show n ≤ n from le_rfl)
  ⟨c.pair i,c.pair (i.pair (colorTest.pair ((u.pair u).pair (w.pair w))))⟩

theorem test_small :
    Small (fun x => shadeCost x.n (Packing.width x.n)) ∧
    Small (fun x => tupleCost x.n (Packing.width x.n)) := by
  have one := number 1
  have two := number 2
  have d := two.times ((number 16).times (width_small.power 5))
  have f := loop_small (d.add one) ((two.times (d.add two)).add one)
  have v := loop_small width_small f
  have c := (v.add (width_exp 17)).add one
  have u := loop_small width_small v
  have w := loop_small width_small ((loop_small ((two.times (width_small.power 3)).add one) f).add one)
  have m := (((u.add u).add one).add ((w.add w).add one)).add one
  exact ⟨(c.add smallN).add one,(c.add ((smallN.add ((one.add m).add one)).add one)).add one⟩

def Test.search (p : Test A a) (d : B) (x : A) : List (A × B) → Job B
  | [] => ⟨d,1⟩
  | (y,v) :: xs =>
    let g := p.run x y
    if g.out then ⟨v,g.cost+2⟩ else
      let z := p.search d x xs
      ⟨z.out,z.cost+g.cost+3⟩

theorem Test.search_eq [DecidableEq A] (p : Test A a) (d : B) (x : A) (xs : List (A × B)) :
    (p.search d x xs).out = (look d x xs).out := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨y,v⟩ := y
    simp only [Test.search,p.ok,look]
    split <;> simp only [ih]

theorem Test.search_bound (p : Test A a) (d : B) (x : A) (xs : List (A × B)) :
    (p.search d x xs).cost ≤ loop xs.length a := by
  induction xs with
  | nil => simp [Test.search,loop]
  | cons y ys ih =>
    obtain ⟨y,v⟩ := y
    have H := p.time x y
    simp only [Test.search,List.length_cons,loop,Nat.succ_mul] at *
    split <;> simp only <;> omega

def kitTests (sz : n ≤ 2^(2^b)) :
    let t := concreteKit sz
    Tests (Fin n) ((t.D → t.K) × t.J) (Points t.D t.K b) (Fast.Report t.K b) n b := by
  let t := concreteKit sz
  letI := t.sizeJ
  letI := t.sizeD
  letI := t.eqK
  letI := t.eqD
  letI := t.field
  letI := t.sizeK
  let Q : Test t.J (2^(17*(b+1))) := by
    have L := t.good.mapsBound
    exact numberTest ((Fintype.card_fin _).symm.le.trans L)
  exact buildTests n b (fieldTest b) Q t.data.dims t.good.allDims
    (t.good.nd.length_le_card.trans t.good.dimsBound)

end Hazard.Build.Costed.Keys
