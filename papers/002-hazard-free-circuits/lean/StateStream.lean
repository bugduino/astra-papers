import HashSchedule

/-! Generate the state keys and parity reports once, before the
hash loops. Each block name is converted by a measured search. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan ScheduleRows
variable {n k b a m : ℕ} {C : Type}

def findName (p : Keys.Test C a) (x : C) : List C → Job ℕ
  | [] => ⟨0,1⟩
  | y :: ys =>
    let r := p.run y x
    if r.out then ⟨0,r.cost+1⟩ else
      let q := findName p x ys
      ⟨q.out+1,q.cost+r.cost+3⟩

theorem findName_ok [DecidableEq C] (p : Keys.Test C a) (x : C) (xs : List C) :
    (findName p x xs).out = xs.idxOf x ∧ (findName p x xs).cost ≤ loop xs.length a := by
  induction xs with
  | nil => simp [findName,loop]
  | cons y ys ih =>
    have H := p.time y x
    rw [findName,List.idxOf_cons]
    split
    next h =>
      have he := (p.ok y x).mp h
      subst y
      simp only [loop,List.length_cons,Nat.succ_mul,beq_self_eq_true,if_true]
      exact ⟨rfl,by omega⟩
    next h =>
      have ne : y ≠ x := mt (p.ok y x).mpr h
      have e : (y == x) = false := by simp [ne]
      simp [e,ih.1]
      simp only [loop,List.length_cons,Nat.succ_mul] at *
      omega

def storedKey (p : Keys.Test C a) (cs : List C) (x : Fin m → C) (y : Counter k) :=
  let v := collect (fun i => findName p (x i) cs) (List.finRange m)
  Job.mk ((y false).val :: (y true).val :: v.out) (v.cost+2)

theorem stored_ok [DecidableEq C] (p : Keys.Test C a) (cs : List C) (hc : cs.length ≤ palette b)
    (x : Fin m → C) (y : Counter k) :
    (storedKey p cs x y).out = Direct.Flat.encode cs (m:=m) (k:=k) (x,y) ∧
    (storedKey p cs x y).cost ≤ loop m (loop (palette b) a) + 2 := by
  constructor
  · simp only [storedKey,collect_eq,fun i => (findName_ok p i cs).1,Direct.Flat.encode,List.ofFn_eq_map]
  · exact Nat.add_le_add_right ((collect_le _ _ _ (fun i _ =>
      (findName_ok p (x i) cs).2)).trans (loop_le List.length_finRange.le (loop_le hc le_rfl))) 2

def makeKeys (p : Keys.Test C a) (cs : List C) (start : C) (m k : ℕ) :=
  let u := vectors cs start (List.finRange m)
  let v := vectors (List.finRange (k+1)) 0 [false,true]
  let r := pairUp u.out v.out (storedKey p cs)
  Job.mk r.out (r.cost+u.cost+v.cost)

def keyTime (m k b a : ℕ) :=
  pairTime (palette b ^ m) ((k+1)^2) (loop m (loop (palette b) a)+2) +
    vecTime m (palette b) (palette b ^ m) + vecTime 2 (k+1) ((k+1)^2)

theorem makeKeys_ok [DecidableEq C] (p : Keys.Test C a) (cs : List C) (start : C)
    (hc : cs.length ≤ palette b) (m k : ℕ) :
    (makeKeys p cs start m k).out = codes cs start m k ∧
    (makeKeys p cs start m k).cost ≤ keyTime m k b a := by
  let u := vectors cs start (List.finRange m)
  let v := vectors (List.finRange (k+1)) 0 [false,true]
  have hu : u.out.length ≤ palette b ^ m := by
    simp only [u,vectors_eq,functions_length,List.length_finRange]
    exact Nat.pow_le_pow_left hc _
  have hv : v.out.length ≤ (k+1)^2 := by simp [v,vectors_eq,functions_length]
  have P : 0 < palette b := Nat.pow_pos (by decide)
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_⟩
  · simp only [makeKeys,pair_eq,vectors_eq,codes,states]
    exact List.map_congr_left (fun z _ => (stored_ok p cs hc z.1 z.2).1)
  · exact (pair_le _ _ _ _ (fun x _ y _ => (stored_ok p cs hc x y).2)).trans
      (pair_mono hu hv le_rfl)
  · exact vectors_le _ _ _ _ _ _ List.length_finRange.le hc P le_rfl
  · exact vectors_le _ _ _ _ _ _ le_rfl List.length_finRange.le (Nat.succ_pos k) le_rfl

def makeReports (k : ℕ) :=
  let v := pairUp [false,true] (List.finRange k) (fun x y => Job.mk (x,y) 1)
  let z := vectors [false,true] false v.out
  Job.mk z.out (v.cost+z.cost)

def reportsTime (k : ℕ) := pairTime 2 k 1 + vecTime (2*k) 2 (2^(2*k))

theorem makeReports_ok (k : ℕ) : (makeReports k).out = reports k ∧
    (makeReports k).cost ≤ reportsTime k := by
  have P : (pairUp [false,true] (List.finRange k) (fun x y => Job.mk (x,y) 1)).out =
      [false,true] ×ˢ List.finRange k := by
    rw [pair_eq]
    exact List.map_id _
  simp only [makeReports,P,vectors_eq]
  refine ⟨rfl,Nat.add_le_add ?_ ?_⟩
  · exact (pair_le _ _ _ 1 (by intros;exact le_rfl)).trans
      (pair_mono le_rfl List.length_finRange.le le_rfl)
  · exact vectors_le _ _ _ _ _ _ (by simp [two_mul]) le_rfl (by decide) le_rfl

def nameTest {U V : Type} (p : Keys.Tests (Fin n) C U V n b) (i : Fin n) :
    Keys.Test C (Keys.shadeCost n b) where
  run x y := p.shade.run (x,i) (y,i)
  ok x y := by rw [p.shade.ok]; simp
  time x y := p.shade.time (x,i) (y,i)

theorem vec_small {x y z : Input → ℕ} (a : Small x) (c : Small y) (d : Small z) :
    Small (fun t => vecTime (x t) (y t) (z t)) := by
  have two := number 2
  have pair := (loop_small (c.times d) two).add (loop_small c (loop_small d (number 3)))
  exact (a.times (pair.add two)).add two

def rowsTime (n k b : ℕ) :=
  keyTime (blockLimit k b) k b (Keys.shadeCost n b) + reportsTime k

theorem rows_small : Small (fun x => rowsTime x.n x.k (Packing.width x.n)) := by
  have one := number 1
  have two := number 2
  have pal := width_exp 37
  have z := (loop_small labels_small (loop_small pal Keys.test_small.1)).add two
  have c := smallK.add one
  have u := c.power 2
  have pair := (loop_small (state_size.times u) z).add
    (loop_small state_size (loop_small u (number 3)))
  have key := (pair.add (vec_small labels_small pal state_size)).add (vec_small two c u)
  have expK : Small (fun x => 2^(2*x.k)) := by
    refine dominated (twoK.power 2) fun x => ?_
    rw [← pow_mul,mul_comm 2]
  have rep := (loop_small (two.times smallK) one).add
    (loop_small two (loop_small smallK (number 3)))
  exact key.add (rep.add (vec_small (two.times smallK) two expK))

end Hazard.Build.Costed.First
