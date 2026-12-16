import Study003Checks

/-!
Study 003, Sections 3–6. Link signs, path summation and clause evaluation.
The parity products below are the four actual capped minima for each parity.
The proof pairs factors after choosing a pair with largest lower endpoint.
It uses no integration or threshold-counting argument.
-/

namespace Study003.Link
noncomputable section

/-- Entries in index order. The order constraint is separate so we can reverse a pair. -/
structure Pair where
  x : ℝ
  y : ℝ

def Good (A : Pair) : Prop := 0 < A.x ∧ A.x < A.y ∧ A.y < 1

def flip (A : Pair) : Pair := ⟨A.y, A.x⟩

def readPair (A : Pair) (i : Bool) : Pair := if i then flip A else A

def m (a b c z : ℝ) : ℝ := min a (min b (min c z))

/-- The order of triples is 001, 010, 100, 111 or 000, 011, 101, 110. -/
def H (A B C : Pair) (z : ℝ) (d : Bool) : ℝ :=
  if d then
    m A.x B.x C.y z * m A.x B.y C.x z * m A.y B.x C.x z * m A.y B.y C.y z
  else
    m A.x B.x C.x z * m A.x B.y C.y z * m A.y B.x C.y z * m A.y B.y C.x z

theorem H_orient (A B C : Pair) (z : ℝ) (i j k d : Bool) :
    H (readPair A i) (readPair B j) (readPair C k) z d =
    H A B C z (d ^^ i ^^ j ^^ k) := by
  cases i <;> cases j <;> cases k <;> cases d <;>
    simp [readPair, flip, H] <;> ring

def v (A B C : Pair) : ℝ := max A.x (max B.x C.x)
def w (A B C : Pair) : ℝ := min A.y (min B.y C.y)

/-- The same three factors survive at every cap, including when the intervals
do not overlap. The function K depends only on the sorted pairs and the cap. -/
def Common (A B C : Pair) : Prop :=
  ∃ K : ℝ → ℝ, (∀ z, 0 < z → 0 < K z) ∧ ∀ z,
    H A B C z true = K z * min (w A B C) z ∧
    H A B C z false = K z * min (min (w A B C) (v A B C)) z

private theorem m_eq_of_le_left {a b c d z : ℝ} (hc : a ≤ c) (hd : a ≤ d) :
    m a b c z = m a b d z := by
  simp only [m, min_left_comm a b, ← min_assoc a c z, ← min_assoc a d z,
    min_eq_left hc, min_eq_left hd]

private theorem common_max {A B C : Pair} (ha : Good A) (hb : Good B) (hc : Good C)
    (hac : A.x ≤ C.x) (hbc : B.x ≤ C.x) : Common A B C := by
  let K := fun z => m A.x B.x C.x z * m A.x B.y C.x z * m A.y B.x C.x z
  refine ⟨K, ?_, ?_⟩
  · intro z hz
    obtain ⟨hax, ha', _⟩ := ha
    obtain ⟨hbx, hb', _⟩ := hb
    have hcx := hc.1
    have hay := hax.trans ha'
    have hby := hbx.trans hb'
    unfold K m
    positivity
  intro z
  have h₀ : m A.x B.x C.y z = m A.x B.x C.x z :=
    m_eq_of_le_left (hac.trans hc.2.1.le) hac
  have h₁ : m A.x B.y C.y z = m A.x B.y C.x z :=
    m_eq_of_le_left (hac.trans hc.2.1.le) hac
  have h₂ : m A.y B.x C.y z = m A.y B.x C.x z := by
    simpa only [m, min_left_comm B.x A.y] using
      (m_eq_of_le_left (b := A.y) (z := z) (hbc.trans hc.2.1.le) hbc)
  have last : m A.y B.y C.x z = min (min (w A B C) (v A B C)) z := by
    simp only [m, w, v, max_eq_right hbc, max_eq_right hac, min_assoc,
      min_eq_right hc.2.1.le, ← min_assoc C.y C.x z]
  simp only [H, Bool.false_eq_true, if_false, if_true, h₀, h₁, h₂, last, K]
  exact ⟨by simp only [w, min_assoc, m], trivial⟩

private theorem H_swapAC (A B C : Pair) (z : ℝ) (d : Bool) :
    H C B A z d = H A B C z d := by
  cases d <;> simp only [H, m, Bool.false_eq_true, if_true, if_false, min_comm,
    min_assoc, min_left_comm] <;> ring

private theorem H_swapBC (A B C : Pair) (z : ℝ) (d : Bool) :
    H A C B z d = H A B C z d := by
  cases d <;> simp only [H, m, Bool.false_eq_true, if_true, if_false, min_comm,
    min_assoc, min_left_comm] <;> ring

theorem common {A B C : Pair} (ha : Good A) (hb : Good B) (hc : Good C) :
    Common A B C := by
  rcases le_total A.x B.x with hab | hba
  · rcases le_total B.x C.x with hbc | hcb
    · exact common_max ha hb hc (hab.trans hbc) hbc
    · have h := common_max ha hc hb hab hcb
      unfold Common at h ⊢
      simpa only [H_swapBC A B C, v, w, max_comm B.x C.x, min_comm B.y C.y] using h
  · rcases le_total A.x C.x with hac | hca
    · exact common_max ha hb hc hac (hba.trans hac)
    · have h := common_max hc hb ha hca hba
      unfold Common at h ⊢
      simpa only [H_swapAC A B C, v, w, max_comm, max_left_comm, max_assoc,
        min_comm, min_left_comm, min_assoc] using h

inductive Kind where
  | L (r : ℝ)
  | R (q : ℝ)
  | D

/-- Weight computed directly from the three pairs in index order. -/
def F (t : Kind) (A B C : Pair) : ℝ :=
  match t with
  | .L r => H A B C r true
  | .R q => H A B C 1 true * H A B C q false
  | .D => H A B C 1 true

def δ (t : Kind) (A B C : Pair) : ℝ := F t A B C - F t A B (flip C)

private theorem H_flip (A B C : Pair) (z : ℝ) (d : Bool) :
    H A B (flip C) z d = H A B C z (!d) := by
  simpa [readPair] using H_orient A B C z false false true d

/-- Odd parity may be represented by reversing any one pair. -/
theorem F_orient (t : Kind) (A B C : Pair) (i j k : Bool) :
    F t (readPair A i) (readPair B j) (readPair C k) =
    if i ^^ j ^^ k then F t A B (flip C) else F t A B C := by
  cases t <;> simp only [F, H_orient, H_flip] <;>
    cases i <;> cases j <;> cases k <;> rfl

private theorem w_le_one {A B C : Pair} (ha : Good A) : w A B C ≤ 1 :=
  (min_le_left _ _).trans ha.2.2.le

/-- The left link with any positive cap. -/
theorem L_sign {A B C : Pair} (ha : Good A) (hb : Good B) (hc : Good C)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ δ (.L r) A B C ∧ (0 < δ (.L r) A B C ↔ v A B C < min (w A B C) r) := by
  obtain ⟨K, hK, h⟩ := common ha hb hc
  have swap : min (min (w A B C) (v A B C)) r =
      min (v A B C) (min (w A B C) r) := by
    rw [min_comm (w A B C) (v A B C), min_assoc]
  simp only [δ, F, H_flip, Bool.not_true, (h r).1, (h r).2, swap, ← mul_sub]
  have hk := hK r hr
  constructor
  · exact mul_nonneg hk.le (sub_nonneg.mpr (min_le_right _ _))
  · rw [mul_pos_iff_of_pos_left hk, sub_pos, min_lt_iff]
    simp

/-- The plain link is the left link at cap 1. -/
theorem D_sign {A B C : Pair} (ha : Good A) (hb : Good B) (hc : Good C) :
    0 ≤ δ .D A B C ∧ (0 < δ .D A B C ↔ v A B C < w A B C) := by
  have h := L_sign ha hb hc (r := 1) zero_lt_one
  rw [min_eq_left (w_le_one ha)] at h
  exact h

private theorem cross_sign {u t q : ℝ} (hu : 0 < u) (hq : 0 < q) :
    let d := t * min (min t u) q - min t u * min t q
    0 ≤ d ∧ (0 < d ↔ max u q < t) := by
  dsimp only
  rw [max_lt_iff]
  rcases le_or_gt t u with htu | hut
  · simp [min_eq_left htu, not_lt.mpr htu]
  rw [min_eq_right hut.le]
  rcases le_or_gt t q with htq | hqt
  · rw [min_eq_left htq, min_eq_left (hut.le.trans htq), mul_comm t u]
    simp [not_lt.mpr htq]
  rw [min_eq_right hqt.le]
  suffices h : 0 < t * min u q - u * q from ⟨h.le, iff_of_true h ⟨hut,hqt⟩⟩
  rcases le_total u q with huq | hqu
  · rw [min_eq_left huq, mul_comm t u, ← mul_sub]
    exact mul_pos hu (sub_pos.mpr hqt)
  · rw [min_eq_right hqu, ← sub_mul]
    exact mul_pos (sub_pos.mpr hut) hq

/-- The right link has the uncapped odd product and the capped even product.
We factor a cross difference, avoiding any division by endpoint values. -/
theorem R_sign {A B C : Pair} (ha : Good A) (hb : Good B) (hc : Good C)
    {q : ℝ} (hq : 0 < q) :
    0 ≤ δ (.R q) A B C ∧ (0 < δ (.R q) A B C ↔ max (v A B C) q < w A B C) := by
  obtain ⟨K, hK, h⟩ := common ha hb hc
  have hk : 0 < K 1 * K q := mul_pos (hK 1 zero_lt_one) (hK q hq)
  have heq : δ (.R q) A B C = K 1 * K q *
      (w A B C * min (min (w A B C) (v A B C)) q -
       min (w A B C) (v A B C) * min (w A B C) q) := by
    have hl := w_le_one (B := B) (C := C) ha
    have hl' : min (w A B C) (v A B C) ≤ 1 := (min_le_left _ _).trans hl
    simp only [δ, F, H_flip, Bool.not_true, Bool.not_false, (h 1).1, (h 1).2,
      (h q).1, (h q).2, min_eq_left hl, min_eq_left hl']
    ring
  have hv : 0 < v A B C := ha.1.trans_le (le_max_left _ _)
  have hp := cross_sign (t := w A B C) hv hq
  rw [heq, mul_pos_iff_of_pos_left hk]
  exact ⟨mul_nonneg hk.le hp.1, hp.2⟩

/-! ## The path with actual edge and endpoint values -/

inductive Test where
  | leaf
  | order

/-- The order test is the sign of the difference of the two named values. -/
def terminal (test : Test) (A : Pair) : ℝ :=
  match test with
  | .leaf => A.y - A.x
  | .order => if A.x < A.y then 1 else if A.y < A.x then -1 else 0

def B (test : Test) (A : Pair) : ℝ :=
  match test with
  | .leaf => A.y - A.x
  | .order => 1

def polarity (b : Bool) : ℝ := if b then -1 else 1

theorem terminal_eval {A : Pair} (ha : Good A) (test : Test) (b : Bool) :
    terminal test (readPair A b) = polarity b * B test A := by
  cases test <;> cases b <;>
    simp [readPair, flip, terminal, polarity, B, ha.2.1, not_lt.mpr ha.2.1.le]

/-- One step records its destination pair. The source pair comes from the
previous step, or from the initial argument. The third pair may recur. -/
structure Step where
  kind : Kind
  dest : Pair
  third : Pair
  bit : Bool

def edge (A : Pair) (s : Step) (i j : Bool) : ℝ :=
  F s.kind (readPair A i) (readPair s.dest j) (readPair s.third s.bit)

/-- Sum over the next bit at each step. The initial bit stays fixed here. -/
def tailSum (test : Test) : Pair → List Step → Bool → ℝ
  | A, [], i => terminal test (readPair A i)
  | A, s :: rest, i =>
      edge A s i false * tailSum test s.dest rest false +
      edge A s i true * tailSum test s.dest rest true

/-- Includes the initial leaf on entry 1 and sums the initial bit as well. -/
def pathSum (test : Test) (A : Pair) (steps : List Step) : ℝ :=
  (readPair A false).y * tailSum test A steps false +
  (readPair A true).y * tailSum test A steps true

def lastPair : Pair → List Step → Pair
  | A, [] => A
  | _, s :: rest => lastPair s.dest rest

def parity : List Step → ℝ
  | [] => 1
  | s :: rest => polarity s.bit * parity rest

def product : Pair → List Step → ℝ
  | _, [] => 1
  | A, s :: rest => δ s.kind A s.dest s.third * product s.dest rest

private theorem edge_difference (A : Pair) (s : Step) (i : Bool) :
    edge A s i false - edge A s i true =
    polarity i * polarity s.bit * δ s.kind A s.dest s.third := by
  simp only [edge, F_orient, δ]
  cases i <;> cases s.bit <;> simp [polarity]

theorem tail_eval (test : Test) (A : Pair) (steps : List Step) (i : Bool)
    (hlast : Good (lastPair A steps)) :
    tailSum test A steps i =
      polarity i * B test (lastPair A steps) * parity steps * product A steps := by
  induction steps generalizing A i with
  | nil => simpa [tailSum, lastPair, parity, product] using terminal_eval hlast test i
  | cons s rest ih =>
    change Good (lastPair s.dest rest) at hlast
    simp only [tailSum, lastPair, ih s.dest false hlast, ih s.dest true hlast,
      parity, product, show polarity false = 1 by rfl, show polarity true = -1 by rfl]
    rw [sub_eq_iff_eq_add.mp (edge_difference A s i)]
    ring

/-- Equation (1) for the actual minima, summing all path bits. No separation
of the triples' intervals is needed. The endpoint must be strictly sorted. -/
theorem path_eval (test : Test) (A : Pair) (steps : List Step)
    (hlast : Good (lastPair A steps)) :
    pathSum test A steps =
      (A.y - A.x) * B test (lastPair A steps) * parity steps * product A steps := by
  simp only [pathSum, tail_eval _ _ _ _ hlast, show polarity false = 1 by rfl,
    show polarity true = -1 by rfl, readPair, if_true, Bool.false_eq_true, if_false, flip]
  ring

/-! ## Exactly when the path has nonzero weight -/

def Kind.allowed : Kind → Prop
  | .L r => 0 < r
  | .R q => 0 < q
  | .D => True

def Kind.active (t : Kind) (A B C : Pair) : Prop :=
  match t with
  | .L r => v A B C < min (w A B C) r
  | .R q => max (v A B C) q < w A B C
  | .D => v A B C < w A B C

theorem link_sign {A B C : Pair} (ha : Good A) (hb : Good B) (hc : Good C)
    {t : Kind} (ht : t.allowed) :
    0 ≤ δ t A B C ∧ (0 < δ t A B C ↔ t.active A B C) := by
  cases t with
  | L r => exact L_sign ha hb hc ht
  | R q => exact R_sign ha hb hc ht
  | D => exact D_sign ha hb hc

def GoodPath : Pair → List Step → Prop
  | A, [] => Good A
  | A, s :: rest =>
    Good A ∧ Good s.third ∧ s.kind.allowed ∧ GoodPath s.dest rest

def AllActive : Pair → List Step → Prop
  | _, [] => True
  | A, s :: rest =>
    s.kind.active A s.dest s.third ∧ AllActive s.dest rest

theorem GoodPath.first {A : Pair} {steps : List Step} (h : GoodPath A steps) :
    Good A := by
  cases steps with
  | nil => exact h
  | cons s rest => exact h.1

theorem GoodPath.last {A : Pair} {steps : List Step} (h : GoodPath A steps) :
    Good (lastPair A steps) := by
  induction steps generalizing A with
  | nil => exact h
  | cons s rest ih => exact ih h.2.2.2

theorem product_sign {A : Pair} {steps : List Step} (h : GoodPath A steps) :
    0 ≤ product A steps ∧ (0 < product A steps ↔ AllActive A steps) := by
  induction steps generalizing A with
  | nil => simp [product, AllActive]
  | cons s rest ih =>
    obtain ⟨ha, hc, hk, hr⟩ := h
    obtain ⟨h₁, e₁⟩ := link_sign ha hr.first hc hk
    obtain ⟨h₂, e₂⟩ := ih hr
    simp only [product, AllActive, ← e₁, ← e₂]
    exact ⟨mul_nonneg h₁ h₂, fun p =>
      ⟨pos_of_mul_pos_left p h₂, pos_of_mul_pos_right p h₁⟩, fun p => mul_pos p.1 p.2⟩

/-- This quantity omits only the sign contributed by the third pairs. -/
def magnitude (test : Test) (A : Pair) (steps : List Step) : ℝ :=
  (A.y - A.x) * B test (lastPair A steps) * product A steps

theorem magnitude_sign (test : Test) {A : Pair} {steps : List Step} (h : GoodPath A steps) :
    0 ≤ magnitude test A steps ∧ (0 < magnitude test A steps ↔ AllActive A steps) := by
  have hb : 0 < B test (lastPair A steps) := by
    cases test with
    | leaf => exact sub_pos.mpr h.last.2.1
    | order => exact zero_lt_one
  have hp := mul_pos (sub_pos.mpr h.first.2.1) hb
  obtain ⟨hn, he⟩ := product_sign h
  rw [magnitude, mul_pos_iff_of_pos_left hp]
  exact ⟨mul_nonneg hp.le hn, he⟩

theorem path_factor (test : Test) {A : Pair} {steps : List Step} (h : GoodPath A steps) :
    pathSum test A steps = parity steps * magnitude test A steps := by
  rw [path_eval test A steps h.last, magnitude]
  ring

theorem parity_ne (steps : List Step) : parity steps ≠ 0 := by
  induction steps with
  | nil => simp [parity]
  | cons s rest ih =>
    rw [parity]
    exact mul_ne_zero (by cases s.bit <;> simp [polarity]) ih

theorem path_nonzero_iff (test : Test) {A : Pair} {steps : List Step} (h : GoodPath A steps) :
    pathSum test A steps ≠ 0 ↔ AllActive A steps := by
  obtain ⟨hn, he⟩ := magnitude_sign test h
  rw [path_factor test h, ← he]
  exact ⟨fun p => lt_of_le_of_ne hn (fun z => p (by rw [← z, mul_zero])),
    fun p => mul_ne_zero (parity_ne steps) p.ne'⟩

/-! ## Blocks used by the paper -/

def entrySteps (r q : ℝ) (U V T : Pair) (b : Bool) : List Step :=
  [⟨.L r, U, T, b⟩, ⟨.R q, V, T, b⟩]

def auxSteps (r q : ℝ) (U V W T : Pair) (b : Bool) : List Step :=
  entrySteps r q U V T b ++ [⟨.D, W, T, b⟩]

theorem parity_append (a b : List Step) : parity (a ++ b) = parity a * parity b := by
  induction a with
  | nil => simp [parity]
  | cons s rest ih => simp only [List.cons_append, parity, ih, mul_assoc]

theorem entry_parity (r q : ℝ) (U V T : Pair) (b : Bool) :
    parity (entrySteps r q U V T b) = 1 := by
  cases b <;> simp [entrySteps, parity, polarity]

theorem aux_parity (r q : ℝ) (U V W T : Pair) (b : Bool) :
    parity (auxSteps r q U V W T b) = polarity b := by
  rw [auxSteps, parity_append, entry_parity]
  simp [parity]

theorem final_parity (P : List Step) (U T : Pair) (b : Bool) :
    parity (P ++ [⟨.D, U, T, b⟩]) = parity P * polarity b := by
  simp [parity_append, parity]

/-- Every active occurrence of a consecutive L,R block forces its shared
third pair to satisfy both inequalities of the literal table. -/
theorem entry_bounds {r q : ℝ} {S U V T : Pair} {b : Bool} {rest : List Step}
    (h : AllActive S (entrySteps r q U V T b ++ rest)) :
    T.x < r ∧ q < T.y := by
  simp only [entrySteps, List.cons_append, List.nil_append, AllActive, Kind.active,
    lt_min_iff, max_lt_iff] at h
  have hl : v S U T < r := h.1.2
  have hr : q < w U V T := h.2.1.2
  exact ⟨(max_lt_iff.mp (max_lt_iff.mp hl).2).2, (lt_min_iff.mp (lt_min_iff.mp hr).2).2⟩

/-- An active block can be extracted anywhere along the path. -/
theorem active_suffix {A : Pair} {pre rest : List Step}
    (h : AllActive A (pre ++ rest)) : AllActive (lastPair A pre) rest := by
  induction pre generalizing A with
  | nil => exact h
  | cons s xs ih => exact ih h.2

theorem path_forces_bounds (test : Test) {r q : ℝ} {S U V T : Pair} {b : Bool}
    {pre rest : List Step}
    (h : GoodPath S (pre ++ (entrySteps r q U V T b ++ rest)))
    (hne : pathSum test S (pre ++ (entrySteps r q U V T b ++ rest)) ≠ 0) :
    T.x < r ∧ q < T.y :=
  entry_bounds (active_suffix (pre := pre) ((path_nonzero_iff test h).mp hne))

/-! ## Independence of the third bits and positivity on the specified box -/

/-- The two lists have exactly the same data apart from third-pair bits.
Bits may even change independently at repeated occurrences. -/
inductive SameData : List Step → List Step → Prop where
  | nil : SameData [] []
  | cons {xs ys : List Step} (t : Kind) (U T : Pair) (a b : Bool) (h : SameData xs ys) :
    SameData (⟨t,U,T,a⟩ :: xs) (⟨t,U,T,b⟩ :: ys)

theorem SameData.factors {xs ys : List Step} (h : SameData xs ys) (A : Pair) :
    lastPair A xs = lastPair A ys ∧ product A xs = product A ys := by
  induction h generalizing A with
  | nil => exact ⟨rfl,rfl⟩
  | cons t U T a b h ih =>
    obtain ⟨he,hp⟩ := ih U
    simp only [lastPair, product, he, hp, and_self]

theorem same_magnitude (test : Test) (A : Pair) {xs ys : List Step} (h : SameData xs ys) :
    magnitude test A xs = magnitude test A ys := by
  simp only [magnitude, (h.factors A).1, (h.factors A).2]

def InBox (A : Pair) : Prop :=
  0 < A.x ∧ A.x < 1 / 4 ∧ 3 / 4 < A.y ∧ A.y < 1

def Kind.inBox : Kind → Prop
  | .L r => 1 / 4 < r ∧ r < 1 / 2
  | .R q => 1 / 2 < q ∧ q < 3 / 4
  | .D => True

def BoxPath : Pair → List Step → Prop
  | A, [] => InBox A
  | A, s :: rest =>
    InBox A ∧ InBox s.third ∧ s.kind.inBox ∧ BoxPath s.dest rest

private theorem quarters : (1:ℝ) / 4 < 3 / 4 := by
  apply div_lt_div_of_pos_right <;> norm_num

theorem InBox.good {A : Pair} (h : InBox A) : Good A :=
  ⟨h.1, h.2.1.trans (quarters.trans h.2.2.1), h.2.2.2⟩

theorem BoxPath.first {A : Pair} {steps : List Step} (h : BoxPath A steps) : InBox A := by
  cases steps with
  | nil => exact h
  | cons s rest => exact h.1

theorem link_in_box {A B C : Pair} (ha : InBox A) (hb : InBox B) (hc : InBox C)
    {t : Kind} (ht : t.inBox) : t.allowed ∧ t.active A B C := by
  have hv : v A B C < 1 / 4 := max_lt ha.2.1 (max_lt hb.2.1 hc.2.1)
  have hw : 3 / 4 < w A B C := lt_min ha.2.2.1 (lt_min hb.2.2.1 hc.2.2.1)
  have sep := hv.trans (quarters.trans hw)
  cases t with
  | L r => exact ⟨lt_trans (by positivity) ht.1, lt_min sep (hv.trans ht.1)⟩
  | R q => exact ⟨lt_trans (by positivity) ht.1, max_lt sep (ht.2.trans hw)⟩
  | D => exact ⟨trivial, sep⟩

theorem BoxPath.valid {A : Pair} {steps : List Step} (h : BoxPath A steps) :
    GoodPath A steps ∧ AllActive A steps := by
  induction steps generalizing A with
  | nil => exact ⟨InBox.good h, trivial⟩
  | cons s rest ih =>
    obtain ⟨ha,hc,ht,hr⟩ := h
    obtain ⟨hp,hq⟩ := link_in_box ha hr.first hc ht
    obtain ⟨hg,hs⟩ := ih hr
    exact ⟨⟨ha.good, hc.good, hp, hg⟩, hq, hs⟩

/-- Pointwise positivity of the full path magnitude on the open box in Section 6.
This theorem makes no claim about integration over the box. -/
theorem magnitude_in_box (test : Test) {A : Pair} {steps : List Step} (h : BoxPath A steps) :
    0 < magnitude test A steps :=
  (magnitude_sign test h.valid.1).2.mpr h.valid.2

/-! ## Clauses from actual occurrences of the six minima -/

structure Literal where
  T : Pair
  bit : Bool
  positive : Bool

def Literal.truth (l : Literal) : Bool := if l.positive then l.bit else !l.bit

/-- The two entries are τ and its partner in equation (2). -/
def Literal.tau (l : Literal) : Pair :=
  if l.positive then flip (readPair l.T l.bit) else readPair l.T l.bit

theorem tau_truth (l : Literal) : l.tau = readPair l.T (!l.truth) := by
  obtain ⟨T,bit,pos⟩ := l
  cases bit <;> cases pos <;> rfl

def literalValue (A : Pair) (r q : ℝ) (u : Bool) (l : Literal) : ℝ :=
  six (readPair A u).x (readPair A u).y l.tau.x l.tau.y r q

/-- No orientation or polarity occurs in this common factor. -/
def commonBase (A : Pair) (r : ℝ) (l : Literal) : ℝ :=
  base A.x l.T.x l.T.y r

def Straddles (A : Pair) (r q : ℝ) : Prop := A.x < r ∧ q < A.y

theorem literal_eval {A : Pair} {r q : ℝ} {l : Literal} (u : Bool)
    (hA : Straddles A r q) (hrq : r < q) (hT : Straddles l.T r q) :
    literalValue A r q u l =
      commonBase A r l * (if l.truth then (if u then r else q) else q) := by
  obtain ⟨htf,htt,hff,hft⟩ :=
    literal_table A.x A.y l.T.x l.T.y r q hA.1 hT.1 hrq hA.2 hT.2
  rw [literalValue, tau_truth, commonBase]
  cases u <;> cases l.truth <;> assumption

def clauseProduct (A : Pair) (r q : ℝ) (u : Bool) (ls : List Literal) : ℝ :=
  (ls.map (literalValue A r q u)).prod

/-- The same auxiliary orientation is used at every occurrence. -/
def clauseDifference (A : Pair) (r q : ℝ) (ls : List Literal) : ℝ :=
  clauseProduct A r q false ls - clauseProduct A r q true ls

theorem reversed_clause (A : Pair) {r q : ℝ} (ls : List Literal) (h : q ≤ r) :
    clauseDifference A r q ls = 0 := by
  have he : ls.map (literalValue A r q false) = ls.map (literalValue A r q true) :=
    List.map_congr_left (fun l _ => reversed_cut A.x A.y l.tau.x l.tau.y r q h)
  simp only [clauseDifference, clauseProduct, he, sub_self]

theorem column_value {A : Pair} {r q : ℝ} {ls : List Literal} (u : Bool)
    (hA : Straddles A r q) (hrq : r < q) (hT : ∀ l ∈ ls, Straddles l.T r q) :
    clauseProduct A r q u ls =
      (ls.map (commonBase A r)).prod * q ^ (ls.length - ls.countP Literal.truth) *
        (if u then r else q) ^ ls.countP Literal.truth := by
  unfold clauseProduct
  induction ls with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := List.forall_mem_cons.mp hT
    simp only [List.map_cons, List.prod_cons, List.length_cons, literal_eval u hA hrq hl,
      ih ht]
    cases he : l.truth with
    | true =>
      rw [List.countP_cons_of_pos he, Nat.succ_sub_succ_eq_sub, pow_succ]
      simp only [if_true]
      ring
    | false =>
      have hc : ls.countP Literal.truth ≤ ls.length := List.countP_le_length
      have he' : ls.length + 1 - ls.countP Literal.truth =
          ls.length - ls.countP Literal.truth + 1 := by omega
      rw [List.countP_cons_of_neg (by simp [he]), he', pow_succ]
      simp only [Bool.false_eq_true, if_false]
      ring

/-- Equation (3) for arbitrary clause length, with repeated entries permitted. -/
theorem clause_value {A : Pair} {r q : ℝ} {ls : List Literal}
    (hA : Straddles A r q) (hrq : r < q) (hT : ∀ l ∈ ls, Straddles l.T r q) :
    clauseDifference A r q ls =
      (ls.map (commonBase A r)).prod * q ^ (ls.length - ls.countP Literal.truth) *
        (q ^ ls.countP Literal.truth - r ^ ls.countP Literal.truth) := by
  rw [clauseDifference, column_value false hA hrq hT, column_value true hA hrq hT, mul_sub]
  rfl

theorem clause_sign {A : Pair} {r q : ℝ} {ls : List Literal}
    (ha : Good A) (hA : Straddles A r q) (hrq : r < q)
    (hg : ∀ l ∈ ls, Good l.T) (hT : ∀ l ∈ ls, Straddles l.T r q) :
    0 ≤ clauseDifference A r q ls ∧
      (0 < clauseDifference A r q ls ↔ ∃ l ∈ ls, l.truth = true) := by
  have hr := ha.1.trans hA.1
  have hq := hr.trans hrq
  have hprod : 0 < (ls.map (commonBase A r)).prod := by
    clear hT
    induction ls with
    | nil => simp
    | cons l ls ih =>
      obtain ⟨hl,ht⟩ := List.forall_mem_cons.mp hg
      rw [List.map_cons, List.prod_cons]
      exact mul_pos (base_pos _ _ _ _ ha.1 hl.1 (hl.1.trans hl.2.1) hr) (ih ht)
  rw [clause_value hA hrq hT, ← List.countP_pos_iff]
  rcases Nat.eq_zero_or_pos (ls.countP Literal.truth) with he | hp
  · simp [he]
  · have h := mul_pos (mul_pos hprod (pow_pos hq (ls.length - ls.countP Literal.truth)))
      (sub_pos.mpr (pow_lt_pow_left₀ hrq hr.le hp.ne'))
    exact ⟨h.le, iff_of_true h hp⟩

#print axioms Study003.Link.tau_truth
#print axioms Study003.Link.literal_eval
#print axioms Study003.Link.reversed_clause
#print axioms Study003.Link.clause_value
#print axioms Study003.Link.clause_sign
#print axioms Study003.Link.path_factor
#print axioms Study003.Link.same_magnitude
#print axioms Study003.Link.magnitude_in_box
#print axioms Study003.Link.H_orient
#print axioms Study003.Link.common
#print axioms Study003.Link.F_orient
#print axioms Study003.Link.L_sign
#print axioms Study003.Link.D_sign
#print axioms Study003.Link.R_sign
#print axioms Study003.Link.path_eval
#print axioms Study003.Link.magnitude_sign
#print axioms Study003.Link.path_nonzero_iff
#print axioms Study003.Link.entry_parity
#print axioms Study003.Link.aux_parity
#print axioms Study003.Link.final_parity
#print axioms Study003.Link.path_forces_bounds

end
end Study003.Link
