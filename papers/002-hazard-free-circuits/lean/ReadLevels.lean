import ReadLiterals

/-! Accumulate sequential lookup costs for every level, state, report
pair, partition, and pair of hash functions. -/
namespace Hazard.Build.Costed.Reads
open Fast Public Direct.Flat Direct Packing Emit Recolor
variable {C U V : Type} {n k b m : ℕ}

def readSection (r : Reader (Fin n) C U V) [DecidableEq C] (cs : List C) (p : Plan (Fin n) C U V)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k)
    (block : Fin n → Fin m) : Work (Fin n) := fun s =>
  let keys := codes cs p.start m k
  let z := walkLevels keys (stage r cs p src hash block) (2*k+1) s
  let r := getBill z.1.2 (freshKey (cs.idxOf p.start) m k)
  (r.1 z.1.1,z.2+r.2)

theorem readSection_ok {r : Reader (Fin n) C U V} [DecidableEq C] (cs : List C) (full : ∀ c, c ∈ cs)
    (p : Plan (Fin n) C U V) (sm : p.Small b) (h : Correct r p (probeTime n b)) (hc : cs.length ≤ palette b)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m) :
    Costs (readSection r cs p src hash block)
      (sectionCode p src (List.finRange n) (reports k) (states cs p.start m k) hash block)
      (localVisits n k b m src.length) := by
  intro s
  let ls := codes cs p.start m k
  let f := stageBill cs p src hash block
  have length : ls.length ≤ rows m k b := by
    simp only [ls,codes,List.length_map]
    simpa only [rows,palette,Fintype.card_fin] using states_size p.start m k hc
  obtain ⟨eq,lim⟩ := walkLevels_eq ls _ f _
    (stage_extra h sm cs src hash block) (2*k+1) s
  obtain ⟨orig,cost⟩ := section_spec cs full p sm hc src hash block s
  have excess := lim.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ length)) _)
  unfold ls f at eq excess
  simp only [readSection,eq,localVisits]
  simp only [sectionJob] at orig cost
  exact ⟨orig,by omega⟩

def workRows (r : Reader (Fin n) C U V) (sc : Schedule n k b) [DecidableEq C] (p : Plan (Fin n) C U V)
    (cs : List C) (src : Mem (Fin n)) : Work (Fin n) :=
  joinWork true (fun f => joinWork false (fun g =>
    joinWork false (readSection r cs p src (fun v => if v then f else g)) (sc.parts f))
    sc.hashes) sc.hashes

theorem workRows_ok {r : Reader (Fin n) C U V} (sc : Schedule n k b) (hs : sc.Small)
    [DecidableEq C] (p : Plan (Fin n) C U V) (sm : p.Small b) (h : Correct r p (probeTime n b)) (cs : List C)
    (full : ∀ c, c ∈ cs) (hc : cs.length ≤ palette b) (src : Mem (Fin n)) :
    Costs (workRows r sc p cs src) (assemble sc p cs src) (charges n k b src.length) := by
  refine join_costs true _ hs.1 fun f => join_costs false _ hs.1 fun g =>
    join_costs false _ (hs.2 f) fun block => ?_
  exact readSection_ok cs full p sm h hc src _ block


end Hazard.Build.Costed.Reads
