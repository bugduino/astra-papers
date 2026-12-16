import Compiler

/-!
Occurrence splitting. A tag has one slot for each occurrence of its
variable. Within a row even repeated occurrences receive distinct slots.
A consecutive chain of equality rows enforces agreement of these slots.
-/
namespace Study003.Compiler
noncomputable section
open scoped Classical
open Gates Link

variable {V : Type} {d : V → ℕ}

abbrev Tag (d : V → ℕ) := Σ i, Fin (d i + 1)
abbrev Edge (d : V → ℕ) := Σ i, Fin (d i)

def place (d : V → ℕ) (i : V) (k : ℕ) : Tag d :=
  ⟨i,⟨min k (d i),Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

def bump (k : V → ℕ) (i : V) (j : V) : ℕ := k j + (if i = j then 1 else 0)

def walk (d : V → ℕ) : (V → ℕ) → List V → List (Tag d)
  | _, [] => []
  | k, i :: is => place d i (k i) :: walk d (bump k i) is

theorem walk_count (d k : V → ℕ) (xs : List V) (h : ∀ i, k i + xs.count i ≤ d i + 1)
    (j : V) (u : Fin (d j + 1)) :
    (walk d k xs).count ⟨j,u⟩ =
      if k j ≤ u.val ∧ u.val < k j + xs.count j then 1 else 0 := by
  induction xs generalizing k with
  | nil => simp [walk]; split_ifs <;> omega
  | cons i xs ih =>
    have h' (v : V) : bump k i v + xs.count v ≤ d v + 1 := by
      specialize h v
      by_cases e : i = v <;> simp [bump, List.count_cons,e] at h ⊢ <;> omega
    rw [walk, List.count_cons, ih _ h']
    by_cases e : i = j
    · subst i
      specialize h j
      simp [List.count_cons] at h
      have hh : k j ≤ d j := by omega
      simp only [beq_iff_eq, place, min_eq_left hh, Sigma.mk.injEq, heq_eq_eq,
        true_and, Fin.ext_iff, bump, if_true, List.count_cons]
      split_ifs <;> omega
    · have ne : place d i (k i) ≠ (⟨j,u⟩ : Tag d) :=
        fun he => e (congrArg Sigma.fst he)
      simp [bump, List.count_cons,e,ne]


def advance : (V → ℕ) → List V → V → ℕ
  | k, [] => k
  | k, i::is => advance (bump k i) is

def mark (d k : V → ℕ) (a : Atom V) : Atom (Tag d) :=
  ⟨place d a.var (k a.var), a.positive⟩

def tagRow (d k : V → ℕ) (b : Block V) : Block (Tag d) :=
  ⟨b.r,b.q,match b.row with
    | .one A x => .one A (mark d k x)
    | .two A B x y => .two A B (mark d k x) (mark d (bump k x.var) y)
    | .three A B C D x y z => .three A B C D (mark d k x) (mark d (bump k x.var) y)
        (mark d (bump (bump k x.var) y.var) z)⟩

def tagAll (d : V → ℕ) : (V → ℕ) → List (Block V) → List (Block (Tag d))
  | _, [] => []
  | k, b::bs => tagRow d k b :: tagAll d (advance k (vars b)) bs

theorem tag_vars (d k : V → ℕ) (bs : List (Block V)) :
    (tagAll d k bs).flatMap vars = walk d k (bs.flatMap vars) := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    rw [tagAll, List.flatMap_cons, ih, List.flatMap_cons]
    obtain ⟨r,q,row⟩ := b
    cases row <;> rfl

theorem tag_length (d k : V → ℕ) (bs : List (Block V)) :
    (tagAll d k bs).length = bs.length := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih => simp [tagAll, ih]

def repeatBits (d : V → ℕ) (x : V → Bool) : Tag d → Bool := fun i => x i.1

theorem tag_sat (d k : V → ℕ) (bs : List (Block V)) (x : V → Bool) :
    sat (repeatBits d x) (tagAll d k bs) ↔ sat x bs := by
  induction bs generalizing k with
  | nil => simp [tagAll]
  | cons b bs ih =>
    rw [tagAll,sat_cons,ih,sat_cons]
    obtain ⟨r,q,row⟩ := b
    cases row <;> rfl

def src (e : Edge d) : Tag d := ⟨e.1,e.2.castSucc⟩
def dst (e : Edge d) : Tag d := ⟨e.1,e.2.succ⟩

theorem src_inj : Function.Injective (src (d := d)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain rfl : i = j := congrArg Sigma.fst h
  simp [src] at h
  rw [h]

theorem dst_inj : Function.Injective (dst (d := d)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain rfl : i = j := congrArg Sigma.fst h
  simp [dst] at h
  rw [h]

def equality (e : Edge d) : Block (Tag d) := two (pos (src e)) (neg (dst e))

theorem equality_count (es : List (Edge d)) (v : Tag d) :
    ((es.map equality).flatMap vars).count v = (es.map src).count v + (es.map dst).count v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.flatMap_cons, List.count_append, ih, List.map_cons, List.map_cons]
    change [src e, dst e].count v + _ = _
    simp only [List.count_cons, List.count_nil]
    omega

theorem nodup_bound [DecidableEq V] (xs : List V) (h : xs.Nodup) (v : V) : xs.count v ≤ 1 := by
  by_cases hv : v ∈ xs
  · exact (List.count_eq_one_of_mem h hv).le
  · exact le_trans (Nat.le_of_not_gt (mt List.count_pos_iff.mp hv)) (Nat.zero_le _)


variable [Fintype V]

def chains (d : V → ℕ) : List (Block (Tag d)) :=
  (Finset.univ : Finset (Edge d)).toList.map equality

theorem chain_count (v : Tag d) : ((chains d).flatMap vars).count v ≤ 2 := by
  rw [chains, equality_count]
  exact Nat.add_le_add (nodup_bound _ ((Finset.univ : Finset (Edge d)).nodup_toList.map (src_inj (d:=d))) _)
    (nodup_bound _ ((Finset.univ : Finset (Edge d)).nodup_toList.map (dst_inj (d:=d))) _)

theorem chain_iff (x : Tag d → Bool) :
    sat x (chains d) ↔ x = repeatBits d (fun i => x ⟨i,0⟩) := by
  have he : sat x (chains d) ↔ ∀ e : Edge d, x (dst e) = x (src e) := by
    constructor
    · intro h e
      have hh := h (equality e) (List.mem_map.mpr ⟨e,by simp,rfl⟩)
      simpa [equality,copy] using hh
    · intro h b hb
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
      simpa [equality,copy] using h e
  rw [he]
  constructor
  · intro h
    funext a
    obtain ⟨i,k⟩ := a
    change x ⟨i,k⟩ = x ⟨i,0⟩
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (h ⟨i,k⟩).trans ih
  · intro h e
    exact (congrFun h (dst e)).trans (congrFun h (src e)).symm

/-- All variables of the register must be represented, including an unused
input. Only genuinely absent variables get a tautological extra row. -/
def absent (bs : List (Block V)) := Finset.univ.filter (fun v => v ∉ bs.flatMap vars)

def pad (bs : List (Block V)) :=
  bs ++ (absent bs).toList.map (fun v => two (pos v) (neg v))

theorem pad_sat (bs : List (Block V)) (x : V → Bool) : sat x (pad bs) ↔ sat x bs := by
  rw [pad,sat_append]
  refine and_iff_left ?_
  intro b hb
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  exact (two_holds ..).mpr (unused _)

theorem pad_mem (bs : List (Block V)) (v : V) : v ∈ (pad bs).flatMap vars := by
  rw [pad,List.flatMap_append,List.mem_append]
  by_cases hv : v ∈ bs.flatMap vars
  · exact .inl hv
  · exact .inr (List.mem_flatMap.mpr ⟨two (pos v) (neg v),
      List.mem_map.mpr ⟨v,by rw [Finset.mem_toList,absent,Finset.mem_filter]; exact ⟨Finset.mem_univ _,hv⟩,rfl⟩,by simp [vars,two,pos,neg]⟩)

def copies (bs : List (Block V)) (v : V) : ℕ := ((pad bs).flatMap vars).count v - 1
abbrev Split (bs : List (Block V)) := Tag (copies bs)

theorem slots (bs : List (Block V)) (v : V) :
    copies bs v + 1 = ((pad bs).flatMap vars).count v :=
  Nat.sub_add_cancel (List.count_pos_iff.mpr (pad_mem bs v))

def normalize (bs : List (Block V)) : List (Block (Split bs)) :=
  tagAll (copies bs) (fun _ => 0) (pad bs) ++ chains (copies bs)

def signCopy (bs : List (Block V)) (s : V) : Split bs := ⟨s,Fin.last (copies bs s)⟩

theorem normal_mk {W : Type} [dec : DecidableEq W] (bs : List (Block W))
    (h : ∀ v : W, 1 ≤ (bs.flatMap vars).count v ∧ (bs.flatMap vars).count v ≤ 3) : Normal bs := by
  have aux (δ : DecidableEq W) :
      ∀ v : W, 1 ≤ (bs.flatMap vars).count v ∧ (bs.flatMap vars).count v ≤ 3 := by
    have e : δ = dec := Subsingleton.elim _ _
    subst δ
    exact h
  exact aux (fun _ _ => Classical.propDecidable _)

theorem normal (bs : List (Block V)) : Normal (normalize bs) := by
  apply normal_mk
  rintro ⟨i,u⟩
  have he : ((tagAll (copies bs) (fun _ => 0) (pad bs)).flatMap vars).count ⟨i,u⟩ = 1 := by
    rw [tag_vars,walk_count]
    · have h := lt_of_lt_of_eq u.isLt (slots bs i)
      simp [h]
    · intro v
      rw [zero_add, slots]
  have h := chain_count (d := copies bs) ⟨i,u⟩
  rw [normalize,List.flatMap_append,List.count_append,he]
  omega

theorem normalized_iff (bs : List (Block V)) (y : Split bs → Bool) :
    sat y (normalize bs) ↔
      sat (fun i => y ⟨i,0⟩) bs ∧ y = repeatBits (copies bs) (fun i => y ⟨i,0⟩) := by
  unfold normalize
  rw [sat_append, chain_iff]
  apply and_congr_left
  intro he
  let x := fun i => y ⟨i,0⟩
  have E : y = repeatBits (copies bs) x := he
  exact (iff_of_eq (congrArg (fun z => sat z (tagAll (copies bs) (fun _ => 0) (pad bs))) E)).trans
    ((tag_sat _ _ _ x).trans (pad_sat _ _))

def normEquiv (bs : List (Block V)) :
    {x : V → Bool // sat x bs} ≃ {y : Split bs → Bool // sat y (normalize bs)} where
  toFun x := ⟨repeatBits (copies bs) x.val, by
    rw [normalize,sat_append,chain_iff,tag_sat,pad_sat]
    exact ⟨x.property,rfl⟩⟩
  invFun y := ⟨fun i => y.val ⟨i,0⟩, ((normalized_iff bs y.val).mp y.property).1⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext ((normalized_iff bs y.val).mp y.property).2.symm

theorem gap_congr {W : Type} [Fintype W] {a : List (Block V)} {b : List (Block W)}
    {s : V} {t : W} (e : {x : V → Bool // sat x a} ≃ {y : W → Bool // sat y b})
    (he : ∀ x, x.val s = (e x).val t) : gap s a = gap t b := by
  rw [gap_sat,gap_sat]
  exact Fintype.sum_equiv e _ _ (fun x => congrArg polarity (he x))

theorem normalize_gap (bs : List (Block V)) (s : V) :
    gap (signCopy bs s) (normalize bs) = gap s bs := by
  exact (gap_congr (s:=s) (t:=signCopy bs s) (normEquiv bs) (fun _ => rfl)).symm


theorem counts (xs : List V) : (∑ i : V, xs.count i) = xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem pad_size (bs : List (Block V)) : (pad bs).length ≤ bs.length + Fintype.card V := by
  rw [pad,List.length_append,List.length_map,Finset.length_toList]
  exact Nat.add_le_add_left (Finset.card_le_univ _) _

omit [Fintype V] in
theorem literal_size (bs : List (Block V)) : (bs.flatMap vars).length ≤ 3 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h : (vars b).length ≤ 3 := by
      obtain ⟨r,q,row⟩ := b
      cases row <;> simp [vars]
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem split_card (bs : List (Block V)) :
    Fintype.card (Split bs) = ((pad bs).flatMap vars).length := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,slots,counts]

theorem chains_size (bs : List (Block V)) :
    (chains (copies bs)).length + Fintype.card V = Fintype.card (Split bs) := by
  rw [chains,List.length_map, Finset.length_toList, Finset.card_univ,
    Fintype.card_sigma,Fintype.card_sigma]
  simp [Finset.sum_add_distrib]

theorem normalize_size (bs : List (Block V)) :
    Fintype.card (Split bs) ≤ 3 * (bs.length + Fintype.card V) ∧
    (normalize bs).length ≤ 4 * (bs.length + Fintype.card V) := by
  have p := pad_size bs
  have h := literal_size (pad bs)
  have hc := split_card bs
  have he := chains_size bs
  rw [normalize,List.length_append,tag_length]
  omega


variable {n m k l : ℕ} (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l)

abbrev Wires := Split (system p q i j)

def output : List (Block (Wires p q i j)) := normalize (system p q i j)
def sign : Wires p q i j := signCopy (system p q i j) none

/-- Linear in the two gate counts and the two witness lengths. -/
def budget (n m k l : ℕ) := 11*((m-n)+(l-k)) + 3*(n+k) + 5

theorem output_normal : Normal (output p q i j) := normal _

theorem output_size :
    Fintype.card (Wires p q i j) ≤ 3 * budget n m k l ∧
    (output p q i j).length ≤ 4 * budget n m k l := by
  have b := system_size p q i j
  have h := normalize_size (system p q i j)
  unfold Wires output budget
  omega

/-- The gap of the concrete normalized list family is the difference
of the numbers of accepting inputs of two arbitrary finite circuits. -/
theorem output_gap :
    gap (sign p q i j) (output p q i j) =
      (Fintype.card (p.Accepted i) : ℝ) - Fintype.card (q.Accepted j) := by
  have h := (normalize_gap (system p q i j) none).trans (system_gap p q i j)
  simpa only [difference, Int.cast_sub, Int.cast_natCast] using h

theorem comparison :
    (gap (sign p q i j) (output p q i j) = 0 ↔
      Fintype.card (p.Accepted i) = Fintype.card (q.Accepted j)) ∧
    (0 < gap (sign p q i j) (output p q i j) ↔
      Fintype.card (p.Accepted i) > Fintype.card (q.Accepted j)) := by
  rw [output_gap, sub_eq_zero, sub_pos]
  norm_cast

/-- The finite signed count can be substituted in the actual orientation
sum, pointwise for either comparison. -/
theorem output_orientations (test : Test) {S : Pair} {T : Wires p q i j → Pair}
    {U : ℕ → Pair} {Z : Pair}
    (h : GoodPath S (schedule T (sign p q i j) U Z (output p q i j))) :
    orientationSum test S T (sign p q i j) U Z (output p q i j) =
    factor test S T (sign p q i j) U Z (output p q i j) *
      ((Fintype.card (p.Accepted i) : ℝ) - Fintype.card (q.Accepted j)) := by
  rw [orientation_sum test h, output_gap]

#print axioms normal
#print axioms normalize_gap
#print axioms output_size
#print axioms output_normal
#print axioms output_gap
#print axioms comparison
#print axioms output_orientations
end
end Study003.Compiler
