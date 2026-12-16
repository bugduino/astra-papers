import TemplateReads

/-! Add full banks to the search bound, then use the measured menu
to construct the actual list of gates. -/
namespace Hazard.Build.Costed
open Fast Public Direct.Flat Direct Packing Emit Recolor
variable {C U V : Type} {n k b m : ℕ}

def paidSection (b : ℕ) [DecidableEq C] (cs : List C) (p : Plan (Fin n) C U V)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k)
    (block : Fin n → Fin m) : Work (Fin n) := fun s =>
  let keys := codes cs p.start m k
  let z := walkLevels keys (paid b cs p src hash block) (2*k+1) s
  let r := getBill z.1.2 (freshKey (cs.idxOf p.start) m k)
  (r.1 z.1.1,z.2+r.2)

def localVisits (n k b m r : ℕ) :=
  limit n k b m + (2*k+1)*(rows m k b * (extraPass n k r + bankPass n k b))

theorem paidSection_ok [DecidableEq C] (cs : List C) (full : ∀ c, c ∈ cs)
    (p : Plan (Fin n) C U V) (sm : p.Small b) (hc : cs.length ≤ palette b)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m) :
    Costs (paidSection b cs p src hash block)
      (sectionCode p src (List.finRange n) (reports k) (states cs p.start m k) hash block)
      (localVisits n k b m src.length) := by
  intro s
  let ls := codes cs p.start m k
  let f := stageBill cs p src hash block
  have length : ls.length ≤ rows m k b := by
    simp only [ls,codes,List.length_map]
    simpa only [rows,palette,Fintype.card_fin] using states_size p.start m k hc
  obtain ⟨eq,lim⟩ := walkLevels_eq ls _ f _
    (paid_extra cs p sm src hash block) (2*k+1) s
  obtain ⟨orig,cost⟩ := section_spec cs full p sm hc src hash block s
  have excess := lim.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ length)) _)
  unfold ls f at eq excess
  simp only [paidSection,eq,localVisits]
  simp only [sectionJob] at orig cost
  exact ⟨orig,by omega⟩

def labor (sc : Schedule n k b) [DecidableEq C] (p : Plan (Fin n) C U V)
    (cs : List C) (src : Mem (Fin n)) : Work (Fin n) :=
  joinWork true (fun f => joinWork false (fun g =>
    joinWork false (paidSection b cs p src (fun v => if v then f else g)) (sc.parts f))
    sc.hashes) sc.hashes

def charges (n k b r : ℕ) :=
  hashLimit n k * (hashLimit n k *
    ((2^(k+(k/b+1)) * 2^(48*k))*localVisits n k b (blockLimit k b) r))

theorem labor_ok (sc : Schedule n k b) (hs : sc.Small)
    [DecidableEq C] (p : Plan (Fin n) C U V) (sm : p.Small b) (cs : List C)
    (full : ∀ c, c ∈ cs) (hc : cs.length ≤ palette b) (src : Mem (Fin n)) :
    Costs (labor sc p cs src) (assemble sc p cs src) (charges n k b src.length) := by
  refine join_costs true _ hs.1 fun f => join_costs false _ hs.1 fun g =>
    join_costs false _ (hs.2 f) fun block => ?_
  exact paidSection_ok cs full p sm hc src _ block

def account (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :=
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  let z := labor sc (menu kit.data) (indices kit.data) src []
  let d := dist z.1.1 z.1.2
  (Op.gate true d d :: z.1.1,z.2)

theorem account_eq (sc : Schedule n k b) (hs : sc.Small)
    (kit : Kit n b) (src : Mem (Fin n)) :
    (account sc kit src).1 = render sc kit src ∧
      (account sc kit src).2 ≤ charges n k b src.length := by
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  obtain ⟨eq,le⟩ := labor_ok sc hs _ (menu_small kit.good) _
    (indices_all kit.good) (index_bound kit.good) src []
  exact ⟨congrArg (fun z : Mem (Fin n) × ℕ =>
    Op.gate true (dist z.1 z.2) (dist z.1 z.2) :: z.1) eq,le⟩


def extras (n k b : ℕ) :=
  hashLimit n k * (hashLimit n k * ((2^(k+(k/b+1)) * 2^(48*k)) *
    ((2*k+1)*(rows (blockLimit k b) k b * bankPass n k b))))

theorem split_cost (n k b r : ℕ) :
    charges n k b r = totalVisits n k b r + extras n k b := by
  unfold charges extras totalVisits localVisits sectionVisits
  simp only [mul_add,add_assoc]

theorem extras_small : Small (fun x => extras x.n x.k (Packing.width x.n)) := by
  have one := number 1
  have table := state_size.times ((smallK.add one).power 2)
  have expK (d : ℕ) : Small (fun x => 2^(d*x.k)) := by
    refine dominated (twoK.power d) (fun x => ?_)
    dsimp only
    rw [← pow_mul,mul_comm d]
  have pairs := (expK 2).times ((expK 2).times bank_small)
  have levels := (((number 2).times smallK).add one).times (table.times pairs)
  exact hash_size.times (hash_size.times ((profile_size.times (expK 48)).times levels))

end Hazard.Build.Costed
