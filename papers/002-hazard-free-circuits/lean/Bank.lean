import Steps

/-!
A dynamic program over two consecutive levels. A lookup never invokes
the previous generator. The implementation uses linear table searches.
The signed allocation count includes all state visits, every public
announcement gate, and one unit per final resolver call. We separately
bound the number of distinct nodes of the physical output.
-/
namespace Hazard.Build
open Fast Emit Recolor Finset
variable {I J A C U V T : Type} {k b : ℕ}

theorem join_extra (s : Bool) {f : J → Wire I} {m : ℕ} {B : Finset (E I)}
    (l : List J) (h : ∀ i, (f i).model.extra B ≤ m) :
    (join s f l).model.extra B ≤ l.length*(m+1)+1 := by
  induction l with
  | nil => simpa [join] using (show (con (!s)).model.extra B ≤ 1 from pays_con B _)
  | cons i l ih =>
    rw [join,List.length_cons,Nat.succ_mul]
    apply (gate_cost _ _ _ _).trans
    have := h i
    omega

theorem duel_extra {f : J → J → Wire I} {m : ℕ} {B : Finset (E I)}
    (l : List J) (h : ∀ x y, (f x y).model.extra B ≤ m) :
    (duel l f).model.extra B ≤ exchange l.length m :=
  join_extra _ _ fun x => join_extra _ _ (h x)

open Classical in
theorem outside_small [Fintype I] (M : Masks I) (w : Word I) :
    (outside M w).card ≤ (stars w).card := card_filter_le _ _

section
variable [DecidableEq A] [DecidableEq I]
  {p : Plan I C U V} {all : List I} {hash : Bool → I → Fin k} {block : I → A}
  {z : Key A C k} {prev : Key A C k → Wire I} {r : Pair k} {i : I} {a : Bool}
  {src : List (Op I)} {msgs : List (Report k)} {B : Finset (E I)}

open Classical in
theorem literal_pays (bank : ∀ t, (prev t).model.nodes ⊆ B) :
    Pays B (literal p all hash block z prev r i a) := by
  unfold literal
  dsimp only
  split
  · apply pays_gate _ _ (pays_lit _ _ _)
    split
    · apply duel_pays
      intro x y
      apply duel_pays
      intro d e
      generalize p.resolve _ _ _ x y d e = result
      cases result with
      | inl v => exact pays_con _ _
      | inr t =>
        change (prev _).model.extra B ≤ 1
        simp [E.extra,sdiff_eq_empty_iff_subset.mpr (bank _)]
    · exact pays_con _ _
  · exact pays_gate _ (parity_pays _ _ _) (pays_lit _ _ _)

theorem visit_extra (small : p.Small b) (hmsgs : msgs.length ≤ 2^(2*k))
    (bank : ∀ t, (prev t).model.nodes ⊆ B) :
    (visit p src all msgs hash block z prev).model.extra B ≤
      perVisit k b all.length (2*(src.length+1)) := by
  apply le_trans _ (exch_le hmsgs (le_refl _))
  apply duel_extra
  intro x y
  apply copy_extra (by unfold width; omega : 1 ≤ width all.length b)
  intro i a
  exact le_trans (literal_pays bank) (literal_cost small)
end

abbrev Board (T I : Type) := List (T × Wire I)
abbrev Step (T I : Type) := T → (T → Wire I) → Wire I

variable [DecidableEq T]

def previous (l : Board T I) (t : T) : Wire I :=
  match l with
  | [] => con false
  | (a,w) :: tail => if t = a then w else previous tail t

def levels (keys : List T) (step : Step T I) : ℕ → Board T I × ℕ
  | 0 => ([],0)
  | d+1 =>
    let old := levels keys step d
    let fresh := keys.map (fun t => (t,step t (previous old.1)))
    (fresh,old.2+(fresh.map fun z => z.2.cost).sum)

def build (keys : List T) (step : Step T I) (d : ℕ) (root : T) : Wire I :=
  let out := levels keys step d
  {previous out.1 root with cost := out.2}

theorem previous_map (keys : List T) (step : T → Wire I) (t : T) (mem : t ∈ keys) :
    previous (keys.map fun i => (i,step i)) t = step t := by
  induction keys with
  | nil => contradiction
  | cons j l ih =>
    rw [List.map_cons,previous]
    split
    next he => exact congrArg step he.symm
    next ne => exact ih ((List.mem_cons.mp mem).resolve_left ne)

variable {keys : List T} {step : Step T I} {m : ℕ}

theorem levels_ok (R : T → Req I) (height : T → ℕ) (full : ∀ t, t ∈ keys)
    (localOk : ∀ t prev,
      (∀ j, height j < height t → ∀ v w, R j v w → (prev j : Wire I).model.stable w v) →
      ∀ v w, R t v w → (step t prev).model.stable w v)
    (d : ℕ) (t : T) (hd : height t < d) :
    ∀ v w, R t v w → (previous (levels keys step d).1 t).model.stable w v := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    simp only [levels,previous_map keys _ t (full t)]
    apply localOk
    intro j hj
    exact ih j (by omega)

theorem levels_cost (fee : ∀ t prev, (step t prev).cost ≤ m) (d : ℕ) :
    (levels keys step d).2 ≤ d*keys.length*m := by
  have batch (l : List T) (prev : T → Wire I) :
      ((l.map fun t => (t,step t prev)).map fun z => z.2.cost).sum ≤ l.length*m := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (fee t prev)
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [levels,Nat.succ_mul,add_mul]
    exact Nat.add_le_add ih (batch _ _)

open Classical in
theorem levels_bank (paid : ∀ B prev, (∀ t, (prev t : Wire I).model.nodes ⊆ B) →
    ∀ t, (step t prev).model.extra B ≤ m) (full : ∀ t, t ∈ keys) (d : ℕ) :
    ∃ B : Finset (E I), B.card ≤ 1+d*keys.length*m ∧
      ∀ t, (previous (levels keys step d).1 t).model.nodes ⊆ B := by
  induction d with
  | zero => exact ⟨{.con false},by simp,fun _ => Finset.Subset.refl _⟩
  | succ d ih =>
    obtain ⟨B,hB,old⟩ := ih
    let go (t : T) := (step t (previous (levels keys step d).1)).model
    let extras := keys.toFinset.biUnion fun t => (go t).nodes \ B
    have bill : extras.card ≤ keys.length*m := by
      apply le_trans _ (Nat.mul_le_mul_right _ (List.toFinset_card_le keys))
      apply card_biUnion_le_card_mul
      exact fun t _ => paid B _ old t
    refine ⟨B ∪ extras,(card_union_le _ _).trans ?_,?_⟩
    · rw [Nat.succ_mul,add_mul,← add_assoc]
      exact Nat.add_le_add hB bill
    intro t
    simp only [levels,previous_map keys _ t (full t)]
    intro g hg
    by_cases h : g ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _
        (mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr (full t),mem_sdiff.mpr ⟨hg,h⟩⟩)

section
variable [DecidableEq I] [DecidableEq A] [DecidableEq C] [Fintype A]

def fixed (p : Plan I C U V) (src : List (Op I)) (all : List I) (msgs : List (Report k))
    (states : List (Key A C k)) (hash : Bool → I → Fin k) (block : I → A) : Wire I :=
  build states (visit p src all msgs hash block) (2*k+1) (initial p A k)

variable {p : Plan I C U V} {all : List I} {hash : Bool → I → Fin k} {block : I → A}
  {states : List (Key A C k)} {src : List (Op I)} {msgs : List (Report k)}

theorem fixed_cost (small : p.Small b) (hmsgs : msgs.length ≤ 2^(2*k))
    (hs : states.length ≤ (2^(37*(b+1)))^(Fintype.card A) * (k+1)^2) :
    (fixed p src all msgs states hash block).cost ≤
      fixedCost k b all.length (Fintype.card A) (2*(src.length+1)) :=
  (levels_cost (keys := states) (step := visit p src all msgs hash block)
    (fun _ _ => visit_cost small hmsgs) (2*k+1)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))

variable [Fintype I]

open Classical in
theorem fixed_size (small : p.Small b) (hmsgs : msgs.length ≤ 2^(2*k))
    (full : ∀ t, t ∈ states)
    (hs : states.length ≤ (2^(37*(b+1)))^(Fintype.card A) * (k+1)^2) :
    (fixed p src all msgs states hash block).net.size ≤
      1+fixedCost k b all.length (Fintype.card A) (2*(src.length+1))+Fintype.card I := by
  obtain ⟨B,hB,paid⟩ := levels_bank (step := visit p src all msgs hash block)
    (fun _ _ old _ => visit_extra small hmsgs old) full (2*k+1)
  rw [Wire.correct]
  apply E.realize_size _ |>.trans
  apply Nat.add_le_add_right
  exact ((card_le_card (paid (initial p A k))).trans hB).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) _)

/-- Correctness is for the output returned by the executable program.
No part of the network construction receives a word, strategy, or
an existentially chosen circuit. -/
theorem fixed_model (sound : p.Sound b) (full : ∀ i, i ∈ all) (nd : all.Nodup)
    (allMsgs : ∀ r, r ∈ msgs) (allStates : ∀ t, t ∈ states)
    {w : Word I} {v : Bool}
    (req : Fixed ((source src).nnf true) hash block b v w) :
    (fixed p src all msgs states hash block).model.stable w v := by
  have work := levels_ok (step := visit p src all msgs hash block)
    (ReqAt p b src hash block) rank allStates
    (fun _ _ h _ _ r => visit_ok sound full nd allMsgs h r)
    (2*k+1) (initial p A k) (by change k+k < 2*k+1; omega)
  exact work v w ⟨req,fun j _ => Or.inl (sound.1 j),(outside_small _ _).trans req.1.1⟩

theorem fixed_run (sound : p.Sound b) (full : ∀ i, i ∈ all) (nd : all.Nodup)
    (allMsgs : ∀ r, r ∈ msgs) (allStates : ∀ t, t ∈ states)
    (w : Word I) (v : Bool) (bound : (stars w).card ≤ k)
    (inj : Set.InjOn (hash v) ↑(stars w))
    (load : ∀ t, ((stars w).filter fun i => block i = t).card ≤ b)
    (out : ∀ x, Ext w x → (source src).eval x = v) :
    (fixed p src all msgs states hash block).net.run w = some v := by
  rw [Wire.correct,E.realize_run]
  apply fixed_model sound full nd allMsgs allStates
  refine ⟨⟨bound,fun x hx => ?_⟩,inj,load⟩
  rw [Circuit.nnf_correct,out x hx]
  rfl
end

#print axioms levels_cost
#print axioms levels_bank
#print axioms fixed_cost
#print axioms fixed_size
#print axioms fixed_run

end Hazard.Build
