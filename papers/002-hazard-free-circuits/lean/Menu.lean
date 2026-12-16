import Fast
import FastBound

/-!
Executable selection for the public stage of recoloring. Input consists
only of public field data, index order and coefficient reports. A scan
counts trials of parameter/map pairs, not bit operations. The cost bound
also covers fictitious transcripts and failed checks.
-/
namespace Hazard.Fast.Menu
open Recolor Polynomial Classical
variable {K J D T : Type} {b : ℕ}

def scan (p : T → Bool) : List T → Option T × ℕ
  | [] => (none,0)
  | a :: xs =>
    if p a then (some a,1)
    else let v := scan p xs; (v.1,v.2+1)

theorem scan_bound (p : T → Bool) (xs : List T) : (scan p xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [scan]
    split
    · simp
    · exact Nat.succ_le_succ ih

theorem scan_found (p : T → Bool) (xs : List T) (a : T) (ha : a ∈ xs) (hp : p a = true) :
    ∃ t, (scan p xs).1 = some t ∧ p t = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [scan]
    split
    next h => exact ⟨x,rfl,h⟩
    next h =>
      have ne : a ≠ x := fun e => h (e ▸ hp)
      exact ih ((List.mem_cons.mp ha).resolve_left ne)

variable [Field K]

def value (c : Coeffs K b) (t : K) := ∑ i, c i * t^i.val

theorem value_ok (c : Coeffs K b) (t : K) : value c t = (unpack c).eval t := by
  let z := (degreeLTEquiv K (2*(b+1)^3+1)).symm c
  have he : degreeLTEquiv K (2*(b+1)^3+1) z = c :=
    (degreeLTEquiv K (2*(b+1)^3+1)).apply_symm_apply c
  have h := eval_eq_sum_degreeLTEquiv z.property t
  rw [show (degreeLTEquiv K (2*(b+1)^3+1)) ⟨z.val,z.property⟩ = c from he] at h
  exact h.symm

def every (x : Report K b) (p : Fin b → Coeffs K b → Bool) : Bool :=
  (List.finRange b).all fun r => match x r with
    | none => true
    | some c => p r c

omit [Field K] in
theorem every_iff (x : Report K b) (p : Fin b → Coeffs K b → Bool) :
    every x p = true ↔ ∀ r c, x r = some c → p r c = true := by
  rw [every,List.all_eq_true]
  constructor
  · intro h r c hc
    simpa only [hc] using h r (List.mem_finRange r)
  · intro h r _
    cases he : x r with
    | none => rfl
    | some c => exact h r c he

variable [DecidableEq K]

def check (nodes : Slot b → K) (pm : Coeffs K b) (v : Bool) (x : Report K b) :=
  every x fun r c => decide (value c (nodes (some (v,r))) ≠ value pm (nodes (some (v,r))))

theorem check_ok (nodes : Slot b → K) (pm : Coeffs K b) (v : Bool) (x : Report K b) :
    check nodes pm v x = true ↔ Valid nodes (unpack pm) v x := by
  simp only [check,every_iff,decide_eq_true_eq,value_ok,Valid]

def fits (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (pm : Coeffs K b) (msg : Bool → Report K b) (u : K × J) :=
  let test := fun (_r : Fin b) (c : Coeffs K b) =>
    decide (maps u.2 (value c u.1) = maps old (value c (nodes none)))
  decide (maps u.2 (value pm u.1) = owner) && every (msg true) test && every (msg false) test

def Fits (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (pm : Coeffs K b) (msg : Bool → Report K b) (u : K × J) : Prop :=
  maps u.2 ((unpack pm).eval u.1) = owner ∧
  ∀ v r c, msg v r = some c →
    maps u.2 ((unpack c).eval u.1) = maps old ((unpack c).eval (nodes none))

omit [DecidableEq K] in
theorem fits_ok (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (pm : Coeffs K b) (msg : Bool → Report K b) (u : K × J) :
    fits maps old owner nodes pm msg u = true ↔ Fits maps old owner nodes pm msg u := by
  simp only [fits,Fits,Bool.and_eq_true,every_iff,decide_eq_true_eq,value_ok]
  constructor
  · rintro ⟨⟨h,ha⟩,hd⟩
    refine ⟨h,?_⟩
    intro v
    cases v
    · exact hd
    · exact ha
  · exact fun h => ⟨⟨h.1,h.2 true⟩,h.2 false⟩

/-- The left branch gives the surviving side's constant. The right
branch gives a shared successor index when the menu is exhaustive. -/
def select (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (pm : Coeffs K b) (msg : Bool → Report K b) (order : List (K × J)) :
    (Bool ⊕ Option (K × J)) × ℕ :=
  if check nodes pm true (msg true) then
    if check nodes pm false (msg false) then
      let out := scan (fits maps old owner nodes pm msg) order
      (.inr out.1,out.2)
    else (.inl true,0)
  else (.inl false,0)

theorem select_bound (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (pm : Coeffs K b) (msg : Bool → Report K b) (order : List (K × J)) :
    (select maps old owner nodes pm msg order).2 ≤ order.length := by
  unfold select
  split
  · split
    · exact scan_bound _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

variable [Fintype K] [Fintype J]

theorem select_ok (large : 16*(b+1)^5 < Fintype.card K)
    (maps : J → K → Color) (cov : Covers (b+1) maps) (old : J) (owner : Color)
    (nodes : Slot b → K) (pm : Coeffs K b) (msg : Bool → Report K b) (order : List (K × J))
    (all : ∀ a, a ∈ order) :
    let out := (select maps old owner nodes pm msg order).1
    (∃ v : Bool, out = .inl (!v) ∧ ¬ Valid nodes (unpack pm) v (msg v)) ∨
    (∃ u, out = .inr (some u) ∧ Fits maps old owner nodes pm msg u) := by
  unfold select
  split
  next ha =>
    split
    next hd =>
      have valid (v : Bool) : Valid nodes (unpack pm) v (msg v) := by
        cases v
        · exact (check_ok _ _ _ _).mp hd
        · exact (check_ok _ _ _ _).mp ha
      obtain ⟨t,j,h⟩ := public_choice large maps cov old owner nodes (unpack pm)
        (unpack_low pm) msg valid
      obtain ⟨u,hout,ok⟩ := scan_found (fits maps old owner nodes pm msg) order (t,j)
        (all _) ((fits_ok _ _ _ _ _ _ _).mpr h)
      exact Or.inr ⟨u,congrArg Sum.inr hout,(fits_ok _ _ _ _ _ _ _).mp ok⟩
    next hd => exact Or.inl ⟨false,rfl,fun h => hd ((check_ok _ _ _ _).mpr h)⟩
  next ha => exact Or.inl ⟨true,rfl,fun h => ha ((check_ok _ _ _ _).mpr h)⟩

abbrev Transcript (K D : Type) (b : ℕ) :=
  (Bool → Fin b → D → K) × (Bool → Report K b)

theorem index_space {q r : ℕ} (size : q ≤ 32*(b+1)^5) (small : r ≤ 2^(17*(b+1))) :
    q*r ≤ msgSlots b ^ 2 := by
  have one : b+1 ≤ (b+1)^11 := Nat.le_self_pow (by decide) _
  have five : (b+1)^5 ≤ (b+1)^11 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [sq]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
    (small.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Total trials for every branch of both pairs of announcements.
The marked polynomial may depend arbitrarily on the first pair. -/
theorem total_trials [Fintype D]
    (small : Fintype.card K ≤ 32*(b+1)^5) (dim : Fintype.card D ≤ b+1)
    (indices : Fintype.card J ≤ 2^(17*(b+1)))
    (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (pm : (Bool → Fin b → D → K) → Coeffs K b)
    (order : List (K × J)) (uniq : order.Nodup) :
    (∑ z : Transcript K D b, (select maps old owner nodes (pm z.1) z.2 order).2)
      ≤ msgSlots b ^ 6 := by
  have bound : Fintype.card (Transcript K D b) ≤ msgSlots b ^ 2 * msgSlots b ^ 2 := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun (α := Bool) (β := Report K b),
      Fintype.card_bool]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (point_size small dim) _)
      (Nat.pow_le_pow_left (report_size small) _)
  have size := uniq.length_le_card
  rw [Fintype.card_prod] at size
  apply (Finset.sum_le_card_nsmul _ _ _ (fun z _ =>
    select_bound maps old owner nodes (pm z.1) z.2 order)).trans
  rw [Finset.card_univ,smul_eq_mul,show (6:ℕ) = (2+2)+2 by decide,pow_add,pow_add]
  exact Nat.mul_le_mul bound (size.trans (index_space small indices))


/-- Cover preprocessing. Count every map/request comparison in every
greedy iteration, including the redundant requests of the formal cover. -/
theorem greedy_searches {K : Type} [Fintype K] (small : Fintype.card K ≤ 32*(b+1)^5) :
    ((3 * Fintype.card K + 1) * 3^(2*(b+1))) *
        Fintype.card (Request K) * Fintype.card (K → Color) ≤ msgSlots b ^ 3 := by
  have five : (b+1)^5 ≤ (b+1)^11 := Nat.pow_le_pow_right (by omega) (by decide)
  have one : b+1 ≤ (b+1)^11 := Nat.le_self_pow (by decide) _
  have reps : (3 * Fintype.card K + 1) * 3^(2*(b+1)) ≤ msgSlots b :=
    (Nat.le_succ _).trans ((maps_bound (Nat.succ_pos b) small).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have width : 2^(3*Fintype.card K) ≤ msgSlots b :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have req : Fintype.card (Request K) ≤ msgSlots b := by
    rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,color_card,← mul_pow]
    apply le_trans _ width
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have maps : Fintype.card (K → Color) ≤ msgSlots b := by
    rw [Fintype.card_fun,color_card]
    apply le_trans _ width
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul reps req) maps

/-- The two preceding trial counts are jointly polynomial in n,
with an exponent independent of k, by fixing k=1 in the width bound. -/
theorem polynomial_menu :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
      msgSlots (Packing.width n)^6 + msgSlots (Packing.width n)^3 ≤ (n+1)^c := by
  obtain ⟨c,h⟩ := (Packing.message_size.power 6).add (Packing.message_size.power 3)
  refine ⟨2*c,fun n hn => ?_⟩
  have hh := h ⟨n,1,0,by decide,hn⟩
  dsimp only [Packing.Input.base] at hh
  rw [mul_one,pow_one] at hh
  rw [pow_mul,sq]
  exact hh.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)

#print axioms polynomial_menu
#print axioms select_ok
#print axioms select_bound
#print axioms total_trials
#print axioms greedy_searches

end Hazard.Fast.Menu
