import SourceLevels

/-! Source-table and compact-state searches for the full program.
Use a fresh table of gate numbers in each copy of the input. -/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public Packing

variable {C U V : Type} {n k b m : ℕ}

def walkSection [DecidableEq C] (cs : List C) (p : Plan (Fin n) C U V)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k)
    (block : Fin n → Fin m) : Work (Fin n) := fun s =>
  let keys := codes cs p.start m k
  let z := walkLevels keys (job cs p src hash block) (2*k+1) s
  let r := getBill z.1.2 (freshKey (cs.idxOf p.start) m k)
  (r.1 z.1.1,z.2+r.2)

def sectionVisits (n k b m r : ℕ) :=
  limit n k b m + (2*k+1)*(rows m k b * extraPass n k r)

theorem walkSection_ok [DecidableEq C] (cs : List C) (full : ∀ c, c ∈ cs)
    (p : Plan (Fin n) C U V) (sm : p.Small b) (hc : cs.length ≤ palette b)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m) :
    Costs (walkSection cs p src hash block)
      (sectionCode p src (List.finRange n) (reports k) (states cs p.start m k) hash block)
      (sectionVisits n k b m src.length) := by
  intro s
  let ls := codes cs p.start m k
  let f := stageBill cs p src hash block
  have length : ls.length ≤ rows m k b := by
    simp only [ls,codes,List.length_map]
    simpa only [rows,palette,Fintype.card_fin] using states_size p.start m k hc
  obtain ⟨eq,lim⟩ := walkLevels_eq ls _ f _
    (job_extra cs p src hash block) (2*k+1) s
  obtain ⟨orig,cost⟩ := section_spec cs full p sm hc src hash block s
  have excess := lim.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ length)) _)
  unfold ls f at eq excess
  simp only [walkSection,eq,sectionVisits]
  simp only [sectionJob] at orig cost
  exact ⟨orig,by omega⟩

def sourceWork (sc : Schedule n k b) [DecidableEq C] (p : Plan (Fin n) C U V)
    (cs : List C) (src : Mem (Fin n)) : Work (Fin n) :=
  joinWork true (fun f => joinWork false (fun g =>
    joinWork false (walkSection cs p src (fun v => if v then f else g)) (sc.parts f))
    sc.hashes) sc.hashes

def totalVisits (n k b r : ℕ) :=
  hashLimit n k * (hashLimit n k *
    ((2^(k+(k/b+1)) * 2^(48*k))*sectionVisits n k b (blockLimit k b) r))

theorem source_ok (sc : Schedule n k b) (hs : sc.Small)
    [DecidableEq C] (p : Plan (Fin n) C U V) (sm : p.Small b) (cs : List C)
    (full : ∀ c, c ∈ cs) (hc : cs.length ≤ palette b) (src : Mem (Fin n)) :
    Costs (sourceWork sc p cs src) (assemble sc p cs src) (totalVisits n k b src.length) := by
  refine join_costs true _ hs.1 fun f => join_costs false _ hs.1 fun g =>
    join_costs false _ (hs.2 f) fun block => ?_
  exact walkSection_ok cs full p sm hc src _ block

def survey (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :=
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  let z := sourceWork sc (menu kit.data) (indices kit.data) src []
  let d := dist z.1.1 z.1.2
  (Op.gate true d d :: z.1.1,z.2)

theorem survey_eq (sc : Schedule n k b) (hs : sc.Small)
    (kit : Kit n b) (src : Mem (Fin n)) :
    (survey sc kit src).1 = render sc kit src ∧
      (survey sc kit src).2 ≤ totalVisits n k b src.length := by
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  obtain ⟨eq,le⟩ := source_ok sc hs _ (menu_small kit.good) _
    (indices_all kit.good) (index_bound kit.good) src []
  exact ⟨congrArg (fun z : Mem (Fin n) × ℕ =>
    Op.gate true (dist z.1 z.2) (dist z.1 z.2) :: z.1) eq,le⟩

def buildSurvey (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  survey (Tables.scheduleFor n k hk hn).val (concreteKit (Packing.enough n)) src

#print axioms survey_eq

end Hazard.Build.Direct.Flat
