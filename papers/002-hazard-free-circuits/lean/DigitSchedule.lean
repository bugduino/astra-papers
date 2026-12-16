import DigitLevels

/-! Obtain a common exponent for state reads and updates, including
the rejected message tuples and the full length of every search. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor Reads ScheduleRows BinaryField.Scan
variable {n k b a m : ℕ} {C U V : Type} {r : Reader (Fin n) C U V} {p : Plan (Fin n) C U V}

def digitPass (n k b : ℕ) :=
  loop (hashLimit n k) (loop (hashLimit n k) (loop (2^(k+(k/b+1)) * 2^(48*k))
    (loop (2*k+1) (loop (rows (blockLimit k b) k b) (loop (2^(2*k)) (loop (2^(2*k))
      (inputsTime n k (blockLimit k b) b)))))))

theorem digit_small : Small (fun x => digitPass x.n x.k (Packing.width x.n)) := by
  have one := number 1
  have two := number 2
  have table := state_size.times ((smallK.add one).power 2)
  have expK (d : ℕ) : Small (fun x => 2^(d*x.k)) := by
    refine dominated (twoK.power d) (fun x => ?_)
    dsimp only
    rw [← pow_mul,mul_comm d]
  have pal := width_exp 37
  have m := message_size.times message_size
  have rows := pal.times (smallN.times ((number 3).times (m.times m)))
  have probe := (loop_small (pal.times smallN) Keys.test_small.1).add
    (loop_small rows Keys.test_small.2)
  have layer {f : Input → ℕ} (h : Small f) :
      Small (fun x => layerFee (msgSlots (Packing.width x.n)) (f x)) :=
    (message_size.times (h.add one)).add one
  have d := (labels_small.add pal).add (number 8)
  have c := (smallN.add d).add probe
  have ch := ((loop_small pal Keys.test_small.1).add (two.times labels_small)).add (number 17)
  have tree := layer (layer (layer (layer ((ch.add probe).add one))))
  have filt := ((((c.add smallN).add smallK).add smallN).add (number 5))
  have u := (((((((tree.add c).add (number 6)).add smallN).add d).add
    (number 3)).add (loop_small smallN filt)).add smallK)
  have pairs := loop_small (expK 2) (loop_small (expK 2) (smallN.times (u.add u)))
  have levels := loop_small ((two.times smallK).add one) (loop_small table pairs)
  exact loop_small hash_size (loop_small hash_size (loop_small (profile_size.times (expK 48)) levels))

def chargeAll (n k b s : ℕ) :=
  loop (hashLimit n k) (loop (hashLimit n k) (loop (2^(k+(k/b+1)) * 2^(48*k))
    (sectionTime' n k (blockLimit k b) b s)))

theorem split_digits (n k b s : ℕ) :
    chargeAll n k b s = totalVisits n k b s + digitPass n k b := by
  unfold chargeAll totalVisits sectionTime' sectionVisits digitPass
  simp only [allTime, extraPass, loop, mul_add, add_assoc]

variable [DecidableEq C]

def ready (t : Keys.Test C (Keys.shadeCost n b))
    (r : Reader (Fin n) C U V) (sc : Schedule n k b)
    (part : Hashes n k → Job (List (Blocks n k b)))
    (p : Plan (Fin n) C U V) (cs : List C) (src : Mem (Fin n)) :=
  directSchedule t (codes cs p.start (blockLimit k b) k) (reports k) (cs.idxOf p.start)
    r sc part p cs src

theorem ready_ok (h : Reads.Correct r p (probeTime n b)) (sm : p.Small b)
    (t : Keys.Test C (Keys.shadeCost n b)) (cs : List C) (hc : cs.length ≤ palette b)
    (full : ∀ c, c ∈ cs) (src : Mem (Fin n)) (sc : Schedule n k b) (hs : sc.Small)
    (part : Hashes n k → Job (List (Blocks n k b)))
    (hp : ∀ f, (part f).out = sc.parts f ∧ (part f).cost ≤ partsTime n k b) :
    Costs (ready t r sc part p cs src) (assemble sc p cs src)
      (chargeAll n k b src.length + scheduleTime n k b) := by
  have eq (a b c : ℕ) : loop a b + a*c = loop a (b+c) := by unfold loop; ring
  rw [chargeAll,scheduleTime,eq]
  refine choose_costs true _ hs.1 fun f s => ?_
  simp only [(hp f).1]
  have H := choose_costs false _ hs.1 (fun g =>
    choose_costs false _ (hs.2 f) (fun block =>
      section_time h sm t cs hc full src (fun v => if v then f else g) block))
  exact ⟨(H s).1,Nat.add_le_add (H s).2 (hp f).2⟩

#print axioms ready_ok

end Hazard.Build.Costed.First
