import ControlVisits

/-! Sum the digit-level jobs over the whole schedule. The full bank
is generated for both signs, even for unused source positions. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor Reads ScheduleRows BinaryField.Scan
variable {n k b a m : ℕ} {C U V : Type} {r : Reader (Fin n) C U V} {p : Plan (Fin n) C U V}

def directStage (t : Keys.Test C a) (msgs : List (Hazard.Build.Report k)) (r : Reader (Fin n) C U V)
    (cs : List C) (p : Plan (Fin n) C U V)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) : Work (Fin n) :=
  choose true (fun a => choose false (fun d => copyJob src
    (bankItem t r cs p hash block l x (fun v => if v then a else d))) msgs) msgs

def directSection (t : Keys.Test C a) (keys : List Digits) (msgs : List (Hazard.Build.Report k)) (root : ℕ)
    (r : Reader (Fin n) C U V) (cs : List C) (p : Plan (Fin n) C U V)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k)
    (block : Fin n → Fin m) : Work (Fin n) := fun s =>
  let z := levelRun keys (directStage t msgs r cs p src hash block) (2*k+1) s
  let v := getBill z.1.2 (freshKey root m k)
  (v.1 z.1.1,z.2+v.2)

def directSchedule (t : Keys.Test C a) (keys : List Digits) (msgs : List (Hazard.Build.Report k)) (root : ℕ)
    (r : Reader (Fin n) C U V) (sc : Schedule n k b)
    (part : Hashes n k → Job (List (Blocks n k b)))
    (p : Plan (Fin n) C U V) (cs : List C) (src : Mem (Fin n)) :
    Work (Fin n) :=
  choose true (fun f s =>
    let rows := part f
    let a := choose false (fun g =>
      choose false (directSection t keys msgs root r cs p src (fun v => if v then f else g)) rows.out)
      sc.hashes s
    (a.1,a.2+rows.cost)) sc.hashes


def inputsTime (n k m b : ℕ) := n*(itemTime n k m b+itemTime n k m b)
def allTime (n k m b s : ℕ) :=
  loop (2^(2*k)) (loop (2^(2*k)) (passCost n s + inputsTime n k m b))
def sectionTime' (n k m b s : ℕ) :=
  limit n k b m + loop (2*k+1) (loop (rows m k b) (allTime n k m b s))

variable [DecidableEq C]

theorem stage_time (h : Reads.Correct r p (probeTime n b)) (sm : p.Small b)
    (t : Keys.Test C (Keys.shadeCost n b)) (cs : List C) (hc : cs.length ≤ palette b)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) :
    Extra (directStage t (reports k) r cs p src hash block l x) (stageBill cs p src hash block l x)
      (allTime n k m b src.length) := by
  have H (msg : Pair k) : Extra (copyJob src (bankItem t r cs p hash block l x msg))
      (prepareCopy src (litBill cs p hash block l x msg))
      (passCost n src.length + inputsTime n k m b) := by
    intro s
    obtain ⟨eq,hc'⟩ := copy_spec src (bankItem t r cs p hash block l x msg) s
    have B := signed_sum (fun _ _ => itemTime n k m b)
      (item_ok h sm t cs hc hash block l x msg) src
    have Y : (prepareCopy [] (fun (_ : Fin n) _ =>
        (constant false,itemTime n k m b))).2 ≤ inputsTime n k m b :=
      copy_cap _ _ _ (fun _ _ => le_rfl)
    rw [eq,B.1]
    exact ⟨rfl,by have := B.2;omega⟩
  have L : Extra (directStage t (reports k) r cs p src hash block l x)
      (stageBill cs p src hash block l x)
      (loop (reports k).length (loop (reports k).length (passCost n src.length + inputsTime n k m b))) :=
    choose_extra _ _ _ _ _ fun _ => choose_extra _ _ _ _ _ fun _ => H _
  intro s
  refine ⟨(L s).1,(L s).2.trans ?_⟩
  exact Nat.add_le_add_left (loop_le (reports_size k) (loop_le (reports_size k) le_rfl)) _

theorem section_time (h : Reads.Correct r p (probeTime n b)) (sm : p.Small b)
    (t : Keys.Test C (Keys.shadeCost n b)) (cs : List C) (hc : cs.length ≤ palette b)
    (full : ∀ c, c ∈ cs) (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k)
    (block : Fin n → Fin m) :
    Costs (directSection t (codes cs p.start m k) (reports k) (cs.idxOf p.start) r cs p src hash block)
      (sectionCode p src (List.finRange n) (reports k) (states cs p.start m k) hash block)
      (sectionTime' n k m b src.length) := by
  intro s
  let ls := codes cs p.start m k
  let f := stageBill cs p src hash block
  have length : ls.length ≤ rows m k b := by
    simp only [ls,codes,List.length_map]
    simpa only [rows,palette,Fintype.card_fin] using states_size p.start m k hc
  obtain ⟨eq,lim⟩ := levelRun_eq ls _ f _
    (stage_time h sm t cs hc src hash block) (2*k+1) s
  obtain ⟨orig,cost⟩ := section_spec cs full p sm hc src hash block s
  have excess := lim.trans (Nat.add_le_add_left (loop_le le_rfl (loop_le length le_rfl)) _)
  unfold ls f at eq excess
  simp only [directSection,eq,sectionTime']
  simp only [sectionJob] at orig cost
  exact ⟨orig,by omega⟩

#print axioms section_time

end Hazard.Build.Costed.First
