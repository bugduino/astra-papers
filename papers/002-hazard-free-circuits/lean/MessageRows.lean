import ScanAnswers

/-! Generate messages before filtering. The bound includes all partial
vectors, the absent-slot symbol and each coefficient list. -/
namespace Hazard.Build.Costed.Rates
open Fast Public BinaryField.Scan Recolor Packing
variable {K D J I : Type} {b : ℕ}

theorem vectors_raw {A B : Type} [DecidableEq A] (vs : List B) (d : B) (xs : List A)
    {n q l : ℕ} (size : 0 < vs.length) (hn : xs.length ≤ n) (hq : vs.length ≤ q)
    (out : (functions vs d xs).length ≤ l) : (vectors vs d xs).cost ≤ vecTime n q l := by
  rw [functions_length] at out
  exact (vectors_le _ _ _ _ _ _ le_rfl le_rfl size out).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hn
      (Nat.add_le_add_right (pair_mono hq le_rfl le_rfl) _)) _)

def components (b : ℕ) := 2*(b+1)^3+1
def fieldMax (b : ℕ) := 32*(b+1)^5
def vectorMax (b : ℕ) := 2^(20*(b+1))
def listMax (b : ℕ) := 2^(17*(b+1))

variable [Field K] [DecidableEq K] [DecidableEq D]
    (p : Data I K J D b)

def rawValues := vectors p.fieldList 0 p.dims
def rawPoints (vs : List (D → K)) := vectors vs (fun _ => 0) (List.finRange b)
def rawCoeff :=
  let v := vectors p.fieldList 0 (List.finRange (components b))
  let a := collect (fun w => Job.mk (some w) 1) v.out
  Job.mk (none :: a.out) (v.cost + a.cost + 1)
def rawReplies (cs : List (Option (Coeffs K b))) := vectors cs none (List.finRange b)

def valueClock (b : ℕ) := vecTime (b+1) (fieldMax b) (vectorMax b)
def pointClock (b : ℕ) := vecTime (b+1) (vectorMax b) (msgSlots b)
def coeffClock (b : ℕ) := vecTime (components b) (fieldMax b) (msgSlots b) + loop (msgSlots b) 1 + 1
def reportClock (b : ℕ) := vecTime (b+1) (msgSlots b) (msgSlots b)

omit [DecidableEq K] [DecidableEq D] in
theorem coeff_eq : (rawCoeff p).out = coefficients p.fieldList 0 (components b) := by
  simp only [rawCoeff,collect_eq,vectors_eq,coefficients]

variable [Fintype K] [Fintype D] [Fintype J] {p}

omit [DecidableEq K] in
theorem value_length (h : Adequate p) : (values p).length ≤ vectorMax b := by
  rw [values,functions_length]
  exact ((Nat.pow_le_pow_left h.nf.length_le_card _).trans
    (Nat.pow_le_pow_right (Fintype.card_pos) h.nd.length_le_card)).trans h.pointsBound

omit [DecidableEq K] [DecidableEq D] in
theorem field_pos (h : Adequate p) : 0 < p.fieldList.length :=
  List.length_pos_of_mem (h.allField 0)

omit [DecidableEq K] in
theorem value_cost (h : Adequate p) :
    (rawValues p).out = values p ∧ (rawValues p).cost ≤ valueClock b :=
  ⟨vectors_eq _ _ _, vectors_raw _ _ _ (field_pos h) (h.nd.length_le_card.trans h.dimsBound)
    (h.nf.length_le_card.trans h.small) (value_length h)⟩

theorem point_cost (h : Adequate p) :
    (rawPoints (b:=b) (values p)).out = sends p ∧
    (rawPoints (b:=b) (values p)).cost ≤ pointClock b :=
  ⟨vectors_eq _ _ _,vectors_raw (values p) (fun _ => 0) (List.finRange b) (List.length_pos_of_mem (values_all h (fun _ => 0)))
    (List.length_finRange.le.trans (Nat.le_succ _)) (value_length h) (menu_small h).1⟩

theorem peel_bound {q n m : ℕ} (h : 1 ≤ n) (le : (q+1)^n ≤ m) : q+1 ≤ m :=
  (pow_one (q+1)).symm.le.trans ((Nat.pow_le_pow_right (Nat.succ_pos q) h).trans le)

omit [DecidableEq K] [DecidableEq D] in
theorem clength (h : Adequate p) (pos : 1 ≤ b) :
    (coefficients p.fieldList 0 (components b)).length ≤ msgSlots b := by
  rw [coefficients_length]
  exact peel_bound pos (menu_numbers (h.nf.length_le_card.trans h.small) h.dimsBound).2

omit [DecidableEq K] [DecidableEq D] in
theorem coeff_cost (h : Adequate p) (pos : 1 ≤ b) :
    (rawCoeff p).cost ≤ coeffClock b := by
  let a := List.finRange (components b)
  have len : (functions p.fieldList 0 a).length ≤ msgSlots b := by
    have H := clength h pos
    rw [coefficients,List.length_cons,List.length_map] at H
    exact (Nat.le_succ _).trans H
  have v := vectors_raw p.fieldList 0 a (field_pos h) List.length_finRange.le
    (h.nf.length_le_card.trans h.small) len
  refine Nat.add_le_add_right (Nat.add_le_add v ?_) 1
  refine le_trans (Costed.collect_le (fun w => Job.mk (some w) 1) (vectors p.fieldList 0 a).out 1 (fun _ _ => le_rfl)) ?_
  rw [vectors_eq]
  exact loop_le len le_rfl

theorem reply_cost (h : Adequate p) (pos : 1 ≤ b) :
    let cs := coefficients p.fieldList 0 (components b)
    (rawReplies (b:=b) cs).out = replies p ∧ (rawReplies (b:=b) cs).cost ≤ reportClock b := by
  let cs := coefficients p.fieldList 0 (components b)
  have hc : 0 < cs.length := by unfold cs; rw [coefficients_length]; exact Nat.succ_pos _
  exact ⟨vectors_eq _ _ _,vectors_raw cs none (List.finRange b) hc
    (List.length_finRange.le.trans (Nat.le_succ _)) (clength h pos) (menu_small h).2⟩

theorem fld_small : Small (fun x => fieldMax (Packing.width x.n)) :=
  (number 32).times (width_small.power 5)

theorem msg_small : Small (fun x =>
    let b := Packing.width x.n
    valueClock b + pointClock b + coeffClock b + reportClock b) := by
  have f := fld_small
  have v := width_exp 20
  have u := ((number 2).times (width_small.power 3)).add (number 1)
  have m := message_size
  exact (((vec_small width_small f v).add (vec_small width_small v m)).add
    (((vec_small u f m).add (loop_small m (number 1))).add (number 1))).add
      (vec_small width_small m m)

end Hazard.Build.Costed.Rates
