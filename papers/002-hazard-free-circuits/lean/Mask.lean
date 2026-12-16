import HazardFPT
import Cover

/-!
Shared network for a fixed pair of star hashes and block assignment.
A color index is kept per block, even if different indices determine
the same coloring. The continuation of a recoloring step can point to
any previously installed output with no charge for a second copy.
-/
namespace Hazard.Fast
noncomputable section
open Classical Finset Recolor

def msgSlots (b : ℕ) := 2^(1026*(b+1)^11)
def switchCost (b : ℕ) := exchange (msgSlots b) (exchange (msgSlots b) 1)
def perVisit (k b n s : ℕ) := exchange (2^(2*k)) (s*(10*n+4+switchCost b))
def fixedCost (k b n m s : ℕ) :=
  (2*k+1)*((2^(37*(b+1)))^m * (k+1)^2)*perVisit k b n s

variable {I A C : Type} {k b : ℕ}

/-- A private two-party subprotocol can branch to an existing output
for each possible new color. It need only preserve the colors of the
other stars on the speaker's own side. -/
def Switch (b : ℕ) (color : C → I → Color) : Prop :=
  ∀ (old : C) (i : I) (owner : Color) (S : Word I → Finset I)
    (R : Req I) (B : Finset (E I)),
    (∀ v w, R v w → (S w).card ≤ b ∧ i ∉ S w) →
    (∀ new : C, Can B (fun v w => R v w ∧ color new i = owner ∧
      ∀ j ∈ S w, color new j = color old j) 0) →
    Can B R (switchCost b)

/-- Install all outputs of one rank using the previous shared gates. -/
theorem append_bank {T : Type} [Fintype T] {B : Finset (E I)} {cost : ℕ}
    (R : T → Req I) (build : ∀ t, Can B (R t) cost) :
    ∃ B' : Finset (E I), B'.card ≤ B.card + Fintype.card T * cost ∧
      ∀ t, Can B' (R t) 0 := by
  choose e pay works using build
  let D := univ.biUnion fun t => (e t).nodes \ B
  have bound : D.card ≤ Fintype.card T * cost := by
    rw [← card_univ]
    apply card_biUnion_le_card_mul
    exact fun t _ => pay t
  refine ⟨B ∪ D,(card_union_le _ _).trans (Nat.add_le_add_left bound _),?_⟩
  intro t
  refine ⟨e t,?_,works t⟩
  have sub : (e t).nodes ⊆ B ∪ D := by
    intro g hg
    by_cases h : g ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_univ _,mem_sdiff.mpr ⟨hg,h⟩⟩)
  simp [E.extra,sdiff_eq_empty_iff_subset.mpr sub]

/-- At each level install all states of rank at most that level. All
requests for any previous state use the same sub-DAG. -/
theorem share {T : Type} [Fintype T] {cost : ℕ}
    (R : T → Req I) (rank : T → ℕ)
    (step : ∀ (B : Finset (E I)) (t : T),
      (∀ j, rank j < rank t → Can B (R j) 0) → Can B (R t) cost)
    (t : T) : Can ∅ (R t) ((rank t+1)*Fintype.card T*cost) := by
  have banks (m : ℕ) : ∃ B : Finset (E I), B.card ≤ m*Fintype.card T*cost ∧
      ∀ j, rank j < m → Can B (R j) 0 := by
    induction m with
    | zero => exact ⟨∅,by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨B,hs,hb⟩ := ih
      obtain ⟨D,hd,hd'⟩ := append_bank (B := B) (cost := cost)
        (fun j : {j // rank j < m+1} => R j.val)
        (fun j => step B j.val (fun a ha => hb a (lt_of_lt_of_le ha (Nat.le_of_lt_succ j.property))))
      refine ⟨D,hd.trans ?_,fun j hj => hd' ⟨j,hj⟩⟩
      rw [Nat.succ_mul,add_mul]
      exact Nat.add_le_add hs (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _))
  obtain ⟨B,hb,h⟩ := banks (rank t+1)
  obtain ⟨e,he,works⟩ := h t (Nat.lt_succ_self _)
  refine ⟨e,?_,works⟩
  have sub : e.nodes ⊆ B :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero he))
  simpa only [E.extra,sdiff_empty] using (card_le_card sub).trans hb

def paint (s : Bool) : Color := if s then .A else .B

theorem paint_inj : Function.Injective paint := by
  intro x y he
  cases x <;> cases y <;> first | rfl | contradiction

theorem paint_used (s : Bool) : paint s ≠ .U := by cases s <;> decide

variable [Fintype I] [DecidableEq A]

def masks (hash : Bool → I → Fin k) (c : I → Color) : Masks I :=
  univ.image fun p : Bool × Fin k =>
    (p.1, univ.filter (fun i => c i = paint p.1 ∧ hash p.1 i = p.2))

theorem masks_card (hash : Bool → I → Fin k) (c : I → Color) :
    (masks hash c).card ≤ 2*k :=
  card_image_le.trans (by simp)

theorem free (hash : Bool → I → Fin k) (c : I → Color) (i : I) :
    (¬∃ m ∈ masks hash c, i ∈ m.2) ↔ c i = .U := by
  constructor
  · intro hn
    have ne (v : Bool) (h : c i = paint v) : False :=
      hn ⟨_,mem_image.mpr ⟨(v,hash v i),mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,h,rfl⟩⟩
    cases he : c i with
    | A => exact (ne true he).elim
    | B => exact (ne false he).elim
    | U => rfl
  · rintro h ⟨m,hm,hi⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp hm
    exact paint_used p.1 ((mem_filter.mp hi).2.1.symm.trans h)

theorem masks_legal {hash : Bool → I → Fin k} {c : I → Color} {v : Bool} {w : Word I}
    (inj : Set.InjOn (hash v) ↑(stars w))
    (ok : ∀ j ∈ stars w, c j = .U ∨ c j = paint v) : legal (masks hash c) v w := by
  intro m hm
  obtain ⟨⟨s,t⟩,_,rfl⟩ := mem_image.mp hm
  intro i hi hwi
  obtain ⟨_,ci,ei⟩ := mem_filter.mp hi
  have hs : s = v := paint_inj (ci.symm.trans
    ((ok i (stars_mem.mpr hwi)).resolve_left fun h => paint_used s (ci.symm.trans h)))
  subst s
  refine ⟨rfl,?_⟩
  intro j hj ne hwj
  exact ne (inj (stars_mem.mpr hwj) (stars_mem.mpr hwi) ((mem_filter.mp hj).2.2.trans ei.symm))

def Fixed (e : E I) (hash : Bool → I → Fin k) (block : I → A) (b : ℕ) : Req I :=
  fun v w => Root e k v w ∧ Set.InjOn (hash v) ↑(stars w) ∧
    ∀ a, ((stars w).filter fun i => block i = a).card ≤ b

def Task (e : E I) (hash : Bool → I → Fin k) (block : I → A) (b : ℕ)
    (c : I → Color) (u : Left) : Req I :=
  fun v w => Fixed e hash block b v w ∧ (∀ j ∈ stars w, c j = .U ∨ c j = paint v) ∧
    (outside (masks hash c) w).card ≤ u v

variable {e : E I} {hash : Bool → I → Fin k} {block : I → A} {c d : I → Color}
  {v s : Bool} {w : Word I} {u : Left} {i : I}

theorem task_state (h : Task e hash block b c u v w) : State e k (masks hash c) u v w :=
  ⟨h.1.1,masks_legal h.1.2.1 h.2.1,h.2.2⟩

theorem promote_color (h : Task e hash block b c u v w)
    (hn : group (masks hash c) i = none) (hw : w i = none ↔ v = s)
    (assign : d i = paint s) (keep : ∀ j ∈ stars w, j ≠ i → d j = c j) :
    Task e hash block b d (after u s) v w := by
  refine ⟨h.1,?_,?_⟩
  · intro j hj
    by_cases he : j = i
    · subst j
      exact Or.inr (assign.trans (congrArg paint (hw.mp (stars_mem.mp hj)).symm))
    rw [keep j hj he]
    exact h.2.1 j hj
  · have no : i ∉ outside (masks hash d) w := fun hi =>
      paint_used s (assign.symm.trans ((free _ _ _).mp (mem_filter.mp hi).2))
    have sub : outside (masks hash d) w ⊆ outside (masks hash c) w := by
      intro j hj
      have ne : j ≠ i := fun e => no (e ▸ hj)
      obtain ⟨hm,hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hm,(free _ _ _).mpr ((keep j hm ne).symm.trans ((free _ _ _).mp hc))⟩
    unfold after
    split
    next hv =>
      have lt : outside (masks hash d) w ⊂ outside (masks hash c) w :=
        (ssubset_iff_of_subset sub).mpr
          ⟨i,mem_filter.mpr ⟨stars_mem.mpr (hw.mpr hv),group_none hn⟩,no⟩
      exact Nat.le_sub_one_of_lt ((card_lt_card lt).trans_le h.2.2)
    next => exact (card_le_card sub).trans h.2.2

def combine (block : I → A) (color : C → I → Color) (palette : A → C) (i : I) :=
  color (palette (block i)) i

variable {B : Finset (E I)} {color : C → I → Color} {palette : A → C}

theorem visit (sw : Switch b color)
    (sup : ∀ s, 0 < u s → ∀ next : A → C,
      Can B (Task e hash block b (combine block color next) (after u s)) 0) :
    Can B (Task e hash block b (combine block color palette) u)
      (perVisit k b (Fintype.card I) e.size) := by
  let c := combine block color palette
  let M := masks hash c
  have hm : Fintype.card (↥M → Bool) ≤ 2 ^ (2*k) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (masks_card _ _)
  apply Can.limit _ (exch_le hm (le_refl _))
  apply reveal_two (report M)
  intro x y
  let p : Msg M := fun v => if v then x else y
  let R : Req I := fun v w => Task e hash block b c u v w ∧ report M w = p v
  change Can B R _
  apply complete_and_run e (fill p)
  · omega
  · intro v w h
    exact h.1.1.1.2 _ (fill_ext p v w)
  · intro i a
    let T : Req I := fun v w => R v w ∧ fill p v w i = need a v
    have reduce (v w) (h : T v w) : LitTask e k M u p i a v w :=
      ⟨⟨task_state h.1.1,h.1.2⟩,h.2⟩
    cases hg : group M i with
    | some m =>
      apply ((covered m hg).weaken reduce).limit
      omega
    | none =>
      let s := !a
      have own (v w) (h : LitTask e k M u p i a v w) (he : w i = none) : v = s := by
        have hf := h.2
        rw [fill,if_pos he,hg] at hf
        exact zero_side a v hf
      refine Can.limit (flag (R := T) (k := switchCost b) (l := 1) s
        (fun w => w i = none) ?_ ((stop_case s own).weaken
          (fun v w h => ⟨reduce v w h.1,h.2⟩))) (by omega)
      by_cases good : 0 < u s
      · let S (w : Word I) := ((stars w).filter fun j => block j = block i).erase i
        apply sw (palette (block i)) i (paint s) S
        · intro v w h
          exact ⟨card_erase_le.trans (h.1.1.1.1.2.2 _),by simp [S]⟩
        · intro new
          apply (sup s good (Function.update palette (block i) new)).weaken
          intro v w h
          have wi : w i = none ↔ v = s :=
            ⟨own v w (reduce v w h.1.1),h.1.2⟩
          apply promote_color h.1.1.1.1 hg wi
          · simpa only [combine,Function.update_self] using h.2.1
          · intro j hj ne
            unfold c combine
            by_cases same : block j = block i
            · rw [same,Function.update_self]
              exact h.2.2 j (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hj,same⟩⟩)
            · rw [Function.update_of_ne same]
      · refine Can.limit (can_con (!s) ?_) (by unfold switchCost exchange; omega)
        intro v w h
        apply Eq.symm
        apply bool_opp
        intro hv
        have room := out_room hg (task_state h.1.1.1) (h.2 hv)
        exact good (hv ▸ room)

abbrev Counter (k : ℕ) := Bool → Fin (k+1)
def remaining (a : Counter k) : Left := fun v => (a v).val
def decrease (a : Counter k) (s : Bool) : Counter k := fun v =>
  ⟨after (remaining a) s v,by
    have := (a v).isLt
    unfold after remaining
    split <;> omega⟩

theorem fixed_with_switch [Fintype A] [Fintype C]
    (e : E I) (hash : Bool → I → Fin k) (block : I → A)
    (hc : Fintype.card C ≤ 2^(37*(b+1))) (start : C) (blank : ∀ i, color start i = .U)
    (sw : Switch b color) :
    Can ∅ (Fixed e hash block b) (fixedCost k b (Fintype.card I) (Fintype.card A) e.size) := by
  let T := (A → C) × Counter k
  let R : T → Req I := fun t =>
    Task e hash block b (combine block color t.1) (remaining t.2)
  let rank : T → ℕ := fun t => remaining t.2 true + remaining t.2 false
  let root : T := (fun _ => start, fun _ => ⟨k,by omega⟩)
  have build (B : Finset (E I)) (t : T)
      (sup : ∀ j, rank j < rank t → Can B (R j) 0) :
      Can B (R t) (perVisit k b (Fintype.card I) e.size) := by
    apply visit sw
    intro s good next
    apply sup (next,decrease t.2 s)
    exact Nat.lt_of_succ_le (dec s (remaining t.2) good).le
  have via := share R rank build root
  apply via.limit
      (l := fixedCost k b (Fintype.card I) (Fintype.card A) e.size) ?_ |>.weaken
  · intro v w h
    have empty (j : I) : combine block color root.1 j = .U := blank j
    exact ⟨h,fun j _ => Or.inl (empty j),(card_filter_le _ _).trans h.1.1⟩
  · have size : Fintype.card T ≤ (2^(37*(b+1)))^(Fintype.card A) * (k+1)^2 := by
      simp only [T,Counter,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    change (k+k+1)*Fintype.card T*_ ≤ _
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)

#print axioms share
#print axioms promote_color
#print axioms visit
#print axioms fixed_with_switch

end
end Hazard.Fast
