import KeyLevels

/-!
The clock here measures the complete collection of state searches.
It includes unsuccessful searches, both signs of every input, every
ordered pair of public messages, every row, partition and hash pair.
There is no unit-cost comparison of states in the measured generator.
-/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public Packing

variable {I C U V T : Type} {n k b : ℕ}

def joinWork (v : Bool) (f : T → Work I) : List T → Work I
  | [] => fun s => (constant (!v) s,0)
  | j::js => fun s =>
    let a := f j s
    let r := joinWork v f js a.1.1
    let t := r.1.1
    ((.gate v (dist t a.1.2) (dist t r.1.2) :: t,t.length),a.2+r.2)

def Costs (a : Work I) (f : Gen I) (cap : ℕ) :=
  ∀ s, (a s).1 = f s ∧ (a s).2 ≤ cap

theorem join_costs (v : Bool) (js : List T) {a : T → Work I} {f : T → Gen I}
    {cap size : ℕ} (le : js.length ≤ size) (h : ∀ t, Costs (a t) (f t) cap) :
    Costs (joinWork v a js) (many v f js) (size*cap) := by
  intro s
  suffices H : (joinWork v a js s).1 = many v f js s ∧
      (joinWork v a js s).2 ≤ js.length*cap from
    ⟨H.1,H.2.trans (Nat.mul_le_mul_right _ le)⟩
  clear le
  induction js generalizing s with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons j js ih =>
    obtain ⟨eq,lim⟩ := h j s
    obtain ⟨ok,fee⟩ := ih (f j s).1
    simp only [joinWork,many,binary,eq,ok,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

def compiled (sc : Schedule n k b) (p : Plan (Fin n) C U V)
    [DecidableEq C] (cs : List C) (src : Mem (Fin n)) : Work (Fin n) :=
  joinWork true (fun f => joinWork false (fun g =>
    joinWork false (sectionJob cs p src (fun v => if v then f else g)) (sc.parts f))
    sc.hashes) sc.hashes

def totalScans (n k b : ℕ) :=
  hashLimit n k * (hashLimit n k *
    ((2^(k+(k/b+1)) * 2^(48*k))*limit n k b (blockLimit k b)))

theorem compiled_cost [DecidableEq C] (sc : Schedule n k b) (hs : sc.Small)
    (p : Plan (Fin n) C U V) (sm : p.Small b) (cs : List C) (full : ∀ c, c ∈ cs)
    (hc : cs.length ≤ palette b) (src : Mem (Fin n)) :
    Costs (compiled sc p cs src) (assemble sc p cs src) (totalScans n k b) := by
  refine join_costs true _ hs.1 fun f => join_costs false _ hs.1 fun g =>
    join_costs false _ (hs.2 f) fun block s => ?_
  exact section_spec cs full p sm hc src (fun v => if v then f else g) block s

def metered (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :=
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  let z := compiled sc (menu kit.data) (indices kit.data) src []
  let d := dist z.1.1 z.1.2
  (Op.gate true d d :: z.1.1,z.2)

theorem metered_eq (sc : Schedule n k b) (hs : sc.Small)
    (kit : Kit n b) (src : Mem (Fin n)) :
    (metered sc kit src).1 = render sc kit src ∧
      (metered sc kit src).2 ≤ totalScans n k b := by
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  obtain ⟨eq,le⟩ := compiled_cost sc hs _ (menu_small kit.good) _
    (indices_all kit.good) (index_bound kit.good) src []
  exact ⟨congrArg (fun z : Mem (Fin n) × ℕ => Op.gate true (dist z.1 z.2) (dist z.1 z.2) :: z.1) eq,le⟩

def measure (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  metered (Tables.scheduleFor n k hk hn).val (concreteKit (Packing.enough n)) src

theorem overhead : Packing.Small (fun x => totalScans x.n x.k (Packing.width x.n)) := by
  have one := number 1
  have two := number 2
  have pal : Packing.Small (fun x => palette (Packing.width x.n)) := by
    refine dominated ((poly_width 1).power 37) (fun x => ?_)
    dsimp only [palette]
    rw [pow_one,← pow_mul,mul_comm 37]
  have blocks : Packing.Small (fun x => blockLimit x.k (Packing.width x.n)) := by
    apply dominated ((smallK.add one).add smallK)
    intro x
    unfold blockLimit
    have := Nat.div_le_self x.k (Packing.width x.n)
    omega
  have table := state_size.times ((smallK.add one).power 2)
  have size := (blocks.add two).times ((smallK.add pal).add (number 4))
  have scanBound := (table.times (size.add (number 3))).add one
  have square := message_size.power 2
  have lit := square.times (square.times scanBound)
  have expK (d : ℕ) : Packing.Small (fun x => 2^(d*x.k)) := by
    refine dominated (twoK.power d) (fun x => ?_)
    dsimp only
    rw [← pow_mul,mul_comm d]
  have stageBound := ((expK 2).power 2).times (smallN.times (lit.add lit))
  have sectionBound := (((two.times smallK).add one).times (table.times stageBound)).add scanBound
  exact hash_size.times (hash_size.times ((profile_size.times (expK 48)).times sectionBound))

/-- The state lookup charge is independent of the source length.
Repeated uses of a signed input use its already prepared template.
This does not bound the time to emit the gates in the templates. -/
theorem scan_clock :
    ∃ c : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)),
      (measure n k hk hn src).1 = emit n k hk hn src ∧
      (measure n k hk hn src).2 ≤ 2^(c*k)*(n+1)^c := by
  obtain ⟨c,h⟩ := overhead
  refine ⟨c,fun n k hk hn src => ?_⟩
  have cap := h ⟨n,k,src.length,hk,hn⟩
  dsimp only [Packing.Input.base] at cap
  rw [mul_one,mul_pow,← pow_mul,mul_comm k c] at cap
  obtain ⟨e,le⟩ := metered_eq _ (Tables.scheduleFor n k hk hn).property.2
    (concreteKit (Packing.enough n)) src
  exact ⟨e,le.trans cap⟩

#print axioms measure
#print axioms scan_clock

end Hazard.Build.Direct.Flat
