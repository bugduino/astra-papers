import MenuKeys

/-! Full signed input banks. Charge a sequential search for each color
or answer, including the answer when it returns a constant. -/
namespace Hazard.Build.Costed
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan
variable {n k b m : ℕ} {I C U V : Type}

attribute [local instance] pairReports

def probeTime (n b : ℕ) :=
  loop (palette b*n) (Keys.shadeCost n b) +
  loop (queryNumber n (palette b) (msgSlots b) (msgSlots b)) (Keys.tupleCost n b)

theorem probe_le [DecidableEq I] [DecidableEq C] [DecidableEq U] [DecidableEq V]
    (is : List I) (cs : List C) (us : List U) (vs : List V)
    (paint : C × I → Job Color) (ask : Transcript I C U V → Job (Bool ⊕ C))
    (hi : is.length ≤ n) (hc : cs.length ≤ palette b)
    (hu : us.length ≤ msgSlots b) (hv : vs.length ≤ msgSlots b)
    (x : C × I) (t : Transcript I C U V) :
    (look .U x (fill (cs ×ˢ is) paint).out).cost +
    (look (.inl false : Bool ⊕ C) t (fill (allQueries is cs us vs) ask).out).cost ≤
      probeTime n b := by
  refine Nat.add_le_add ((look_le _ _ _).trans (loop_le ?_ (Nat.zero_le _)))
    ((look_le _ _ _).trans (loop_le ?_ (Nat.zero_le _)))
  · simp only [fill,collect_eq,List.length_map,List.length_product]
    exact Nat.mul_le_mul hc hi
  · simp only [fill,collect_eq,List.length_map,query_len,queryNumber]
    gcongr

/-- Covered letters use a color at the branch, one for the key and at
most four for each member of the parity filter. Uncovered letters use
one color and at most one answer per ordered four-message tuple. -/
def asks (p : Plan (Fin n) C U V) (block : Fin n → Fin m)
    (z : Direct.Flat.State m C k) (i : Fin n) (a : Bool) :=
  if combine block p.color z.1 i = .U then
    1 + if 0 < remaining z.2 (!a) then p.first.length^2*p.second.length^2 else 0
  else 2+4*(List.finRange n).length

def quota (n b : ℕ) := 2+4*n+(msgSlots b)^2*(msgSlots b)^2

theorem asks_le (p : Plan (Fin n) C U V) (sm : p.Small b) (block : Fin n → Fin m)
    (z : Direct.Flat.State m C k) (i : Fin n) (a : Bool) :
    asks p block z i a ≤ quota n b := by
  have H := Nat.mul_le_mul (Nat.pow_le_pow_left sm.1 2) (Nat.pow_le_pow_left sm.2 2)
  simp only [asks,quota,List.length_finRange]
  split_ifs <;> omega

def layerFee (length unit : ℕ) := length*(unit+1)+1

def treeFee (x y d : ℕ) :=
  layerFee x (layerFee x (layerFee y (layerFee y (d+1))))

theorem treeFee_le {x y a d : ℕ} (u : x ≤ a) (v : y ≤ a) :
    treeFee x y d ≤ treeFee a a d := by
  unfold treeFee layerFee
  gcongr

def perTree (n b : ℕ) := treeFee (msgSlots b) (msgSlots b) (probeTime n b)+3

def bankTime (n b : ℕ) :=
  let c := quota n b * probeTime n b + perTree n b
  n*(c+c)

def reads (p : Plan (Fin n) C U V) (block : Fin n → Fin m)
    (z : Direct.Flat.State m C k) (b : ℕ) :=
  (prepareCopy [] (fun i a => (constant false,asks p block z i a * probeTime n b + perTree n b))).2

theorem reads_le (p : Plan (Fin n) C U V) (sm : p.Small b) (block : Fin n → Fin m)
    (z : Direct.Flat.State m C k) :
    reads p block z b ≤ bankTime n b :=
  copy_cap _ _ _ (fun i a => Nat.add_le_add_right (Nat.mul_le_mul_right _ (asks_le p sm block z i a)) _)

theorem bank_small : Small (fun x => bankTime x.n (Packing.width x.n)) := by
  have pal := width_exp 37
  have m := message_size.times message_size
  have rows := pal.times (smallN.times ((number 3).times (m.times m)))
  have probe := (loop_small (pal.times smallN) Keys.test_small.1).add (loop_small rows Keys.test_small.2)
  have square := message_size.power 2
  have unit := (((number 2).add ((number 4).times smallN)).add (square.times square)).times probe
  have layer {f : Input → ℕ} (h : Small f) :
      Small (fun x => layerFee (msgSlots (Packing.width x.n)) (f x)) :=
    (message_size.times (h.add (number 1))).add (number 1)
  have tree := (layer (layer (layer (layer (probe.add (number 1)))))).add (number 3)
  exact smallN.times ((unit.add tree).add (unit.add tree))

variable [DecidableEq C]

def paid (b : ℕ) (cs : List C) (p : Plan (Fin n) C U V) (src : Mem (Fin n))
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) : Work (Fin n) := fun s =>
  let z := job cs p src hash block l x s
  (z.1,z.2 + (reports k).length*((reports k).length*reads p block (decode cs p.start m k x) b))

def bankPass (n k b : ℕ) := 2^(2*k)*(2^(2*k)*bankTime n b)

theorem paid_extra (cs : List C) (p : Plan (Fin n) C U V) (sm : p.Small b)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) :
    Extra (paid b cs p src hash block l x) (stageBill cs p src hash block l x)
      (extraPass n k src.length + bankPass n k b) := by
  intro s
  obtain ⟨eq,h⟩ := job_extra cs p src hash block l x s
  refine ⟨eq,?_⟩
  rw [← add_assoc]
  exact Nat.add_le_add h (Nat.mul_le_mul (reports_size k)
    (Nat.mul_le_mul (reports_size k) (reads_le p sm block _)))

end Hazard.Build.Costed
