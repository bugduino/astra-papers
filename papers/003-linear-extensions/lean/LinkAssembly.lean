import LinkWeights
import Mathlib.Tactic.NormNum

/-!
Study 003, Sections 5–6. Orientations at fixed sorted upper coordinates.

A path begins at S, uses successive fresh pairs from U and ends at Z.
A triple of steps for a clause has one auxiliary bit shared by all its
literal occurrences. We explicitly sum that bit at its place in the path.
The last step uses the sign variable. No integration is performed here.
-/

namespace Study003.Link
noncomputable section
open scoped Classical

variable {ι : Type}

/-- The two kinds of item before the final D in the table of Section 5. -/
inductive Item (ι : Type) where
  | entry (r q : ℝ) (i : ι)
  | aux (r q : ℝ) (A : Pair) (xs : List (Atom ι))

def asLits (T : ι → Pair) (σ : ι → Bool) (xs : List (Atom ι)) : List Literal :=
  xs.map (fun x => x.lit T σ)

def Item.value (T : ι → Pair) (σ : ι → Bool) : Item ι → ℝ
  | .entry _ _ _ => 1
  | .aux r q A xs => clauseDifference A r q (asLits T σ xs)

/-- For bookkeeping only, put every third bit at zero, including the last one. -/
def zeroSteps (T : ι → Pair) (s : ι) (U : ℕ → Pair) (Z : Pair) :
    ℕ → List (Item ι) → List Step
  | _, [] => [⟨.D, Z, T s, false⟩]
  | n, .entry r q i :: rest =>
    entrySteps r q (U n) (U (n+1)) (T i) false ++ zeroSteps T s U Z (n+2) rest
  | n, .aux r q A _ :: rest =>
    auxSteps r q (U n) (U (n+1)) (U (n+2)) A false ++ zeroSteps T s U Z (n+3) rest

/-- Raw sum over all auxiliary and path orientations, for fixed variable bits.
The accumulator pre stores only steps with a chosen third-pair orientation.
Every branch of each auxiliary decision uses the corresponding six-minimum
products. No signs have been inserted by hand. -/
def expanded (test : Test) (S : Pair) (T : ι → Pair) (s : ι)
    (U : ℕ → Pair) (Z : Pair) (σ : ι → Bool) :
    ℕ → List Step → List (Item ι) → ℝ
  | _, pre, [] => pathSum test S (pre ++ [⟨.D,Z,T s,σ s⟩])
  | n, pre, .entry r q i :: rest =>
    expanded test S T s U Z σ (n+2)
      (pre ++ entrySteps r q (U n) (U (n+1)) (T i) (σ i)) rest
  | n, pre, .aux r q A xs :: rest =>
    clauseProduct A r q false (asLits T σ xs) *
      expanded test S T s U Z σ (n+3)
        (pre ++ auxSteps r q (U n) (U (n+1)) (U (n+2)) A false) rest +
    clauseProduct A r q true (asLits T σ xs) *
      expanded test S T s U Z σ (n+3)
        (pre ++ auxSteps r q (U n) (U (n+1)) (U (n+2)) A true) rest

private theorem same_pre (pre : List Step) {xs ys : List Step} (h : SameData xs ys) :
    SameData (pre ++ xs) (pre ++ ys) := by
  induction pre with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨t,U,T,b⟩ := p
    exact .cons t U T b b ih

private theorem same_self (xs : List Step) : SameData xs xs := by
  simpa only [List.append_nil] using same_pre xs SameData.nil

private theorem entry_mag (test : Test) (S : Pair) (pre post : List Step)
    (r q : ℝ) (U V T : Pair) (b : Bool) :
    magnitude test S ((pre ++ entrySteps r q U V T b) ++ post) =
    magnitude test S (pre ++ (entrySteps r q U V T false ++ post)) := by
  rw [List.append_assoc]
  apply same_magnitude
  apply same_pre
  exact .cons _ _ _ _ _ (.cons _ _ _ _ _ (same_self post))

private theorem aux_mag (test : Test) (S : Pair) (pre post : List Step)
    (r q : ℝ) (U V W T : Pair) (b : Bool) :
    magnitude test S ((pre ++ auxSteps r q U V W T b) ++ post) =
    magnitude test S (pre ++ (auxSteps r q U V W T false ++ post)) := by
  rw [List.append_assoc]
  apply same_magnitude
  apply same_pre
  exact .cons _ _ _ _ _ (.cons _ _ _ _ _ (.cons _ _ _ _ _ (same_self post)))

private theorem last_snoc (pre : List Step) (S : Pair) (p : Step) :
    lastPair S (pre ++ [p]) = p.dest := by
  induction pre generalizing S with
  | nil => rfl
  | cons q rest ih => exact ih q.dest

private theorem final_eval (test : Test) (S Z T : Pair) (pre : List Step) (b : Bool)
    (hz : Good Z) :
    pathSum test S (pre ++ [⟨.D,Z,T,b⟩]) =
      parity pre * polarity b * magnitude test S (pre ++ [⟨.D,Z,T,false⟩]) := by
  have he : SameData (pre ++ [⟨.D,Z,T,b⟩]) (pre ++ [⟨.D,Z,T,false⟩]) :=
    same_pre pre (.cons _ _ _ _ _ .nil)
  rw [← same_magnitude test S he, path_eval test _ _ (by rw [last_snoc]; exact hz),
    final_parity, magnitude]
  ring

/-- Equation (1) combined with summation of all clause auxiliaries. -/
theorem expanded_eval (test : Test) (S : Pair) (T : ι → Pair) (s : ι)
    (U : ℕ → Pair) (Z : Pair) (σ : ι → Bool) (n : ℕ)
    (pre : List Step) (items : List (Item ι)) (hz : Good Z) :
    expanded test S T s U Z σ n pre items =
      parity pre * polarity (σ s) * magnitude test S (pre ++ zeroSteps T s U Z n items) *
        (items.map (Item.value T σ)).prod := by
  induction items generalizing n pre with
  | nil => simp only [expanded, zeroSteps, List.map_nil, List.prod_nil, mul_one,
      final_eval _ _ _ _ _ _ hz]
  | cons item rest ih =>
    cases item with
    | entry r q i =>
      rw [expanded, ih, zeroSteps, parity_append, entry_parity, entry_mag]
      simp only [List.map_cons, List.prod_cons, Item.value, mul_one, one_mul]
    | aux r q A xs =>
      rw [expanded, ih, ih, zeroSteps, parity_append, parity_append, aux_parity, aux_parity,
        aux_mag, aux_mag]
      simp only [List.map_cons, List.prod_cons, Item.value, clauseDifference,
        show polarity false = 1 by rfl, show polarity true = -1 by rfl]
      ring

/-! ## The schedule generated by the exact-one lists -/

def Block.items : Block ι → List (Item ι)
  | ⟨r,q,.one A x⟩ =>
    [.entry r q x.var, .aux r q A [x]]
  | ⟨r,q,.two A B x y⟩ =>
    [.entry r q x.var, .entry r q y.var, .aux r q A [x,y], .aux r q B [x.neg,y.neg]]
  | ⟨r,q,.three A B C D x y z⟩ =>
    [.entry r q x.var, .entry r q y.var, .entry r q z.var, .aux r q A [x,y,z],
      .aux r q B [x.neg,y.neg], .aux r q C [x.neg,z.neg], .aux r q D [y.neg,z.neg]]

def Item.fits (T : ι → Pair) : Item ι → Prop
  | .entry r q i => Fits r q (T i)
  | .aux r q A _ => Fits r q A

theorem Block.items_eval (b : Block ι) (T : ι → Pair) (σ : ι → Bool) :
    (b.items.map (Item.value T σ)).prod = b.value T σ := by
  obtain ⟨r,q,row⟩ := b
  cases row <;> simp [Block.items, Item.value, asLits, Block.value, Row.value, mul_assoc]

theorem items_eval (bs : List (Block ι)) (T : ι → Pair) (σ : ι → Bool) :
    ((bs.flatMap Block.items).map (Item.value T σ)).prod =
      (bs.map (Block.value T σ)).prod := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, Block.items_eval, ih]
    rfl

theorem Block.from_items {b : Block ι} {T : ι → Pair} (h : ∀ i ∈ b.items, i.fits T) :
    b.admissible T := by
  intro _
  obtain ⟨r,q,row⟩ := b
  cases row <;> simp only [Block.items, List.forall_mem_cons, Item.fits] at h
  · obtain ⟨hx,ha,_⟩ := h
    exact ⟨ha,hx⟩
  · obtain ⟨hx,hy,ha,hb,_⟩ := h
    exact ⟨ha,hb,hx,hy⟩
  · obtain ⟨hx,hy,hz,ha,hb,hc,hd,_⟩ := h
    exact ⟨ha,hb,hc,hd,hx,hy,hz⟩

/-- A nonzero path magnitude supplies every bound needed by every block. -/
theorem items_fit {T : ι → Pair} {s : ι} {U : ℕ → Pair} {S Z : Pair} {n : ℕ}
    {items : List (Item ι)} (hg : GoodPath S (zeroSteps T s U Z n items))
    (ha : AllActive S (zeroSteps T s U Z n items)) :
    ∀ i ∈ items, i.fits T := by
  induction items generalizing S n with
  | nil => simp
  | cons i rest ih =>
    rw [List.forall_mem_cons]
    cases i with
    | entry r q j =>
      rw [zeroSteps] at hg ha
      exact ⟨⟨hg.2.1, entry_bounds ha⟩, ih hg.2.2.2.2.2.2 ha.2.2⟩
    | aux r q A xs =>
      rw [zeroSteps, auxSteps, List.append_assoc] at hg ha
      exact ⟨⟨hg.2.1, entry_bounds ha⟩, ih hg.2.2.2.2.2.2.2.2.2 ha.2.2.2⟩

private theorem last_append (S : Pair) (xs ys : List Step) :
    lastPair S (xs ++ ys) = lastPair (lastPair S xs) ys := by
  induction xs generalizing S with
  | nil => rfl
  | cons x rest ih => exact ih x.dest

theorem last_zero (S : Pair) (T : ι → Pair) (s : ι) (U : ℕ → Pair)
    (Z : Pair) (n : ℕ) (items : List (Item ι)) :
    lastPair S (zeroSteps T s U Z n items) = Z := by
  induction items generalizing S n with
  | nil => rfl
  | cons item rest ih =>
    cases item <;> rw [zeroSteps, last_append, ih]

/-- Path geometry without any orientation dependence. -/
def schedule (T : ι → Pair) (s : ι) (U : ℕ → Pair) (Z : Pair) (bs : List (Block ι)) :=
  zeroSteps T s U Z 0 (bs.flatMap Block.items)

theorem schedule_bounds (test : Test) {S : Pair} {T : ι → Pair} {s : ι}
    {U : ℕ → Pair} {Z : Pair} {bs : List (Block ι)}
    (hg : GoodPath S (schedule T s U Z bs))
    (hm : magnitude test S (schedule T s U Z bs) ≠ 0) : ∀ b ∈ bs, b.admissible T := by
  obtain ⟨hn,he⟩ := magnitude_sign test hg
  have hf := items_fit hg (he.mp (lt_of_le_of_ne hn (Ne.symm hm)))
  intro b hb
  exact Block.from_items (fun i hi => hf i (List.mem_flatMap.mpr ⟨b,hb,hi⟩))

/-- The raw orientation sum, including all variable, auxiliary and path bits. -/
def orientationSum [Fintype ι] (test : Test) (S : Pair) (T : ι → Pair) (s : ι)
    (U : ℕ → Pair) (Z : Pair) (bs : List (Block ι)) : ℝ :=
  ∑ σ : ι → Bool, expanded test S T s U Z σ 0 [] (bs.flatMap Block.items)

/-- A prescribed common weight independent of assignments. -/
def factor (test : Test) (S : Pair) (T : ι → Pair) (s : ι)
    (U : ℕ → Pair) (Z : Pair) (bs : List (Block ι)) : ℝ :=
  magnitude test S (schedule T s U Z bs) * (bs.map (Block.weight T)).prod

/-- The pointwise signed-count identity in Section 6, for either comparison.
There is no assumption of satisfiability, or of any nonzero link difference. -/
theorem orientation_sum [Fintype ι] (test : Test) {S : Pair} {T : ι → Pair} {s : ι}
    {U : ℕ → Pair} {Z : Pair} {bs : List (Block ι)}
    (hg : GoodPath S (schedule T s U Z bs)) :
    orientationSum test S T s U Z bs = factor test S T s U Z bs * gap s bs := by
  have hz := hg.last
  rw [schedule, last_zero] at hz
  rw [orientationSum, factor, ← signed_family s (schedule_bounds test hg)]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [expanded_eval _ _ _ _ _ _ _ _ _ _ hz, items_eval]
  simp only [parity, one_mul, List.nil_append, schedule]

theorem factor_criterion (test : Test) {S : Pair} {T : ι → Pair} {s : ι}
    {U : ℕ → Pair} {Z : Pair} {bs : List (Block ι)}
    (hg : GoodPath S (schedule T s U Z bs)) :
    0 ≤ factor test S T s U Z bs ∧
      (0 < factor test S T s U Z bs ↔
        AllActive S (schedule T s U Z bs) ∧ ∀ b ∈ bs, b.r < b.q) := by
  obtain ⟨hn,he⟩ := magnitude_sign test hg
  rw [factor, ← he]
  exact factor_sign hn (schedule_bounds test hg)

/-! ## Positivity on the open box from Section 6 -/

def Item.ordered : Item ι → Prop
  | .entry r q _ => r < q
  | .aux r q _ _ => r < q

theorem items_ordered {T : ι → Pair} {s : ι} {U : ℕ → Pair} {S Z : Pair} {n : ℕ}
    {items : List (Item ι)} (h : BoxPath S (zeroSteps T s U Z n items)) :
    ∀ i ∈ items, i.ordered := by
  induction items generalizing S n with
  | nil => simp
  | cons i rest ih =>
    rw [List.forall_mem_cons]
    cases i with
    | entry r q j =>
      rw [zeroSteps] at h
      have hr : r < 1 / 2 := h.2.2.1.2
      have hq : 1 / 2 < q := h.2.2.2.2.2.1.1
      exact ⟨hr.trans hq, ih h.2.2.2.2.2.2⟩
    | aux r q A xs =>
      rw [zeroSteps] at h
      have hr : r < 1 / 2 := h.2.2.1.2
      have hq : 1 / 2 < q := h.2.2.2.2.2.1.1
      exact ⟨hr.trans hq, ih h.2.2.2.2.2.2.2.2.2⟩

private theorem block_ordered {b : Block ι} (h : ∀ i ∈ b.items, i.ordered) : b.r < b.q := by
  obtain ⟨r,q,row⟩ := b
  cases row <;> simp only [Block.items, List.forall_mem_cons, Item.ordered] at h <;> exact h.1

theorem factor_in_box (test : Test) {S : Pair} {T : ι → Pair} {s : ι}
    {U : ℕ → Pair} {Z : Pair} {bs : List (Block ι)}
    (h : BoxPath S (schedule T s U Z bs)) :
    0 < factor test S T s U Z bs := by
  apply (factor_criterion test h.valid.1).2.mpr
  refine ⟨h.valid.2, ?_⟩
  intro b hb
  exact block_ordered (fun i hi => items_ordered h i (List.mem_flatMap.mpr ⟨b,hb,hi⟩))

/-- The gap's sign, including an exact tie, is preserved at every point
of the specified box. -/
theorem sign_in_box [Fintype ι] (test : Test) {S : Pair} {T : ι → Pair} {s : ι}
    {U : ℕ → Pair} {Z : Pair} {bs : List (Block ι)}
    (h : BoxPath S (schedule T s U Z bs)) :
    (orientationSum test S T s U Z bs = 0 ↔ gap s bs = 0) ∧
    (0 < orientationSum test S T s U Z bs ↔ 0 < gap s bs) ∧
    (orientationSum test S T s U Z bs < 0 ↔ gap s bs < 0) := by
  have hp := factor_in_box test h
  rw [orientation_sum test h.valid.1, mul_pos_iff_of_pos_left hp, mul_eq_zero]
  refine ⟨by simp [hp.ne'], Iff.rfl, ?_⟩
  rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hp, neg_pos]

/-! ## Nonemptiness of the box for every list pattern -/

def Item.inBox (T : ι → Pair) : Item ι → Prop
  | .entry r q i => InBox (T i) ∧ (Kind.L r).inBox ∧ (Kind.R q).inBox
  | .aux r q A _ => InBox A ∧ (Kind.L r).inBox ∧ (Kind.R q).inBox

theorem box_of_items {T : ι → Pair} {s : ι} {U : ℕ → Pair} {S Z : Pair} {n : ℕ}
    {items : List (Item ι)} (hS : InBox S) (hZ : InBox Z)
    (hU : ∀ k, InBox (U k)) (hs : InBox (T s)) (hi : ∀ i ∈ items, i.inBox T) :
    BoxPath S (zeroSteps T s U Z n items) := by
  induction items generalizing S n with
  | nil => exact ⟨hS,hs,trivial,hZ⟩
  | cons i rest ih =>
    obtain ⟨h,hr⟩ := List.forall_mem_cons.mp hi
    cases i with
    | entry r q j =>
      exact ⟨hS,h.1,h.2.1,hU n,h.1,h.2.2,ih (hU (n+1)) hr⟩
    | aux r q A xs =>
      exact ⟨hS,h.1,h.2.1,hU n,h.1,h.2.2,hU (n+1),h.1,trivial,ih (hU (n+2)) hr⟩

def samplePair : Pair := ⟨1/8,7/8⟩

def Row.sample : Row ι → Row ι
  | .one _ x => .one samplePair x
  | .two _ _ x y => .two samplePair samplePair x y
  | .three _ _ _ _ x y z => .three samplePair samplePair samplePair samplePair x y z

def Block.sample (b : Block ι) : Block ι := ⟨3/8,5/8,b.row.sample⟩

theorem sample_gap [Fintype ι] (s : ι) (bs : List (Block ι)) :
    gap s (bs.map Block.sample) = gap s bs := by
  have he (σ : ι → Bool) (b : Block ι) : b.sample.row.holds σ = b.row.holds σ := by
    obtain ⟨r,q,row⟩ := b
    cases row <;> rfl
  unfold gap
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, he]

private theorem sample_pair_box : InBox samplePair := by
  norm_num [InBox, samplePair]

private theorem sample_items (b : Block ι) :
    ∀ i ∈ b.sample.items, i.inBox (fun _ => samplePair) := by
  have hl : (Kind.L (3/8)).inBox := by norm_num [Kind.inBox]
  have hr : (Kind.R (5/8)).inBox := by norm_num [Kind.inBox]
  obtain ⟨r,q,row⟩ := b
  cases row <;> simp [Block.sample, Row.sample, Block.items, Item.inBox, sample_pair_box, hl, hr]

/-- Every input has a point in the box after changing only its real coordinates.
Equal coordinates across different pairs are allowed in this pointwise model. -/
theorem sample_box (s : ι) (bs : List (Block ι)) :
    BoxPath samplePair (schedule (fun _ => samplePair) s (fun _ => samplePair)
      samplePair (bs.map Block.sample)) := by
  refine box_of_items sample_pair_box sample_pair_box (fun _ => sample_pair_box)
    sample_pair_box ?_
  intro i hi
  obtain ⟨b,hb,hbi⟩ := List.mem_flatMap.mp hi
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact sample_items a i hbi

#print axioms Study003.Link.sample_box
#print axioms Study003.Link.sample_gap
#print axioms Study003.Link.factor_in_box
#print axioms Study003.Link.sign_in_box
#print axioms Study003.Link.expanded_eval
#print axioms Study003.Link.items_eval
#print axioms Study003.Link.schedule_bounds
#print axioms Study003.Link.orientation_sum
#print axioms Study003.Link.factor_criterion

end
end Study003.Link
