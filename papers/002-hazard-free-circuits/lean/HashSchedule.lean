import HashAssembly
import ScheduledOutput

/-! A table indexed by all possible group loads. An admissible profile
can only request indices between zero and k. The local table is
prepared once, before the outer pair of hash loops. -/
namespace Hazard.Build.Costed.First
open Fast Public Packing Tables BinaryField.Scan ScheduleRows
variable {n k b : ℕ}

def localRows (n b v : ℕ) :=
  if light : v ≤ b then Job.mk [fun _ : Fin n => (0 : Fin (v+1))] 2 else
    let a := make n (2^b) v (by omega)
    let z := collect (fun f => freeze (List.finRange n) 0 (fun i => (f i).castSucc)) a.out
    Job.mk z.out (a.cost+z.cost)

def localTime (n k b : ℕ) := 2+tariff n k b+loop (2^(48*k)) (loop n 2)

theorem local_eq (sz : n ≤ 2^(2^b)) (v : ℕ) :
    (localRows n b v).out = lists sz v := by
  by_cases light : v ≤ b
  · simp [localRows,lists,light]
  have H := make_ok (Nat.pow_pos (by decide : 0 < 2) (n:=b))
    (show 0 < v by omega) sz le_rfl le_rfl
  simp only [localRows,lists,dif_neg light,collect_eq,freeze_eq _ List.mem_finRange,H.1]

theorem local_cost (sz : n ≤ 2^(2^b)) (v : ℕ) (vk : v ≤ k) :
    (localRows n b v).cost ≤ localTime n k b := by
  by_cases light : v ≤ b
  · simp only [localRows,dif_pos light,localTime]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have wp : 0 < v := by omega
  have H := make_ok (Nat.pow_pos (by decide : 0 < 2) (n:=b))
    wp sz vk (show 2^b ≤ lengthCap n b from Nat.le_add_left _ _)
  have B := (lists_bound sz v).2.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 48 vk))
  rw [lists,dif_neg light,List.length_map,← H.1] at B
  rw [localRows,dif_neg light]
  refine Nat.add_le_add (H.2.trans (Nat.le_add_left _ _)) ?_
  exact (collect_le _ _ _ (fun _ _ => frozen _ _ _ List.length_finRange.le)).trans
    (loop_le B le_rfl)

def tables (n k b : ℕ) :=
  let v (i) := localRows n b i
  let c := (List.ofFn fun i : Fin (k+1) => (v i.val).cost).sum
  Job.mk (show Source n from fun i => (v i).out) c

theorem tables_ok (sz : n ≤ 2^(2^b)) (k : ℕ) :
    (tables n k b).out = lists sz ∧ (tables n k b).cost ≤ (k+1)*localTime n k b := by
  refine ⟨funext (local_eq sz),?_⟩
  simp only [tables,Fin.sum_ofFn]
  exact (Finset.sum_le_sum (s:=Finset.univ)
    (fun (i : Fin (k+1)) _ => local_cost sz i.val (Nat.le_of_lt_succ i.isLt))).trans
      (by simp)

theorem requested (v : Profile k b) (i : Group k b) :
    (v.val i).val ∈ List.range (k+1) := List.mem_range.mpr (v.val i).isLt

def chooseParts (hb : 1 ≤ b) (L : Source n) (f : Hashes n k) :=
  let v := profilesJob k b
  let a := gather (fun u => blockRows hb f u L) v.out
  Job.mk a.out (a.cost+v.cost)

def start (n k : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) :=
  let v := globalRows n k hk
  let t := tables n k b
  let q := chooseParts (k:=k) hb t.out
  let sc : Schedule n k b := ⟨v.out,fun f => (q f).out⟩
  Job.mk (sc,q) (v.cost+t.cost)

def startTime (n k b : ℕ) := tariff n k b + (k+1)*localTime n k b

theorem start_ok (hk : 1 ≤ k) (hn : k ≤ n) (hb : 1 ≤ b) (sz : n ≤ 2^(2^b)) :
    (start n k hk hb).out = ((automatic n k b hk hn hb sz).val,partitions hb sz) ∧
      (start n k hk hb).cost ≤ startTime n k b := by
  obtain ⟨e,h⟩ := global_ok hk hn b
  obtain ⟨f,g⟩ := tables_ok sz k
  refine ⟨?_,Nat.add_le_add h g⟩
  have E : chooseParts (k:=k) hb (lists sz) = partitions hb sz := rfl
  simp only [start,e,f,E]
  exact congrArg (fun u => (u,partitions (k:=k) hb sz)) (congrArg (Schedule.mk (hashes n k hk hn).val)
    (funext fun q => (partitions_ok hk hn hb sz q).1))

theorem start_small : Small (fun x => startTime x.n x.k (Packing.width x.n)) := by
  have t := tariff_small
  have s : Small (fun x => 2^(48*x.k)) := by
    refine dominated (twoK.power 48) fun x => ?_
    rw [← pow_mul,mul_comm 48]
  have z := ((number 2).add t).add (loop_small s (loop_small smallN (number 2)))
  exact t.add ((smallK.add (number 1)).times z)

end Hazard.Build.Costed.First
