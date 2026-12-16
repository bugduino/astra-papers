import Build
import Mask

/-!
Direct synthesis of the local transitions. The generator receives
public lists of choices and a public resolver. Correctness refers to
the permissions required of that resolver, without referring to a
separating circuit or to preselected private words.
-/
namespace Hazard.Build
open Recolor Fast Emit Finset

variable {I A C U V : Type} {k b : ℕ}

structure Plan (I C U V : Type) where
  color : C → I → Color
  start : C
  first : List U
  second : List V
  resolve : C → I → Color → U → U → V → V → Bool ⊕ C

def Plan.Sound (p : Plan I C U V) (b : ℕ) : Prop :=
  (∀ i, p.color p.start i = .U) ∧ (∀ x, x ∈ p.first) ∧ (∀ y, y ∈ p.second) ∧
  ∀ old i owner (S : Word I → Finset I),
    ∃ send : Word I → U, ∀ x y, ∃ reply : Word I → V,
      ∀ a d v (w : Word I), (S w).card ≤ b → i ∉ S w →
        send w = (if v then x else y) → reply w = (if v then a else d) →
        match p.resolve old i owner x y a d with
        | .inl z => z = v
        | .inr new => p.color new i = owner ∧ ∀ j ∈ S w, p.color new j = p.color old j

def Plan.Small (p : Plan I C U V) (b : ℕ) :=
  p.first.length ≤ msgSlots b ∧ p.second.length ≤ msgSlots b

def decideLeaf (cont : C → Wire I) : Bool ⊕ C → Wire I
  | .inl z => con z
  | .inr t => {cont t with cost := 1}

def reroute (p : Plan I C U V) (old : C) (i : I) (owner : Color)
    (cont : C → Wire I) :=
  duel p.first fun x y => duel p.second fun a d =>
    decideLeaf cont (p.resolve old i owner x y a d)

theorem reroute_cost {p : Plan I C U V} (small : p.Small b) (old i owner cont) :
    (reroute p old i owner cont).cost ≤ switchCost b := by
  apply le_trans _ (exch_le small.1 (exch_le small.2 (le_refl 1)))
  apply duel_cost
  intro x y
  apply duel_cost
  intro a d
  cases p.resolve old i owner x y a d <;> exact le_rfl

theorem reroute_ok {p : Plan I C U V} (sound : p.Sound b)
    (old i owner) (cont : C → Wire I) (S : Word I → Finset I) (v : Bool) (w : Word I)
    (sz : (S w).card ≤ b) (missing : i ∉ S w)
    (success : ∀ t, p.color t i = owner → (∀ j ∈ S w, p.color t j = p.color old j) →
      (cont t).model.stable w v) :
    (reroute p old i owner cont).model.stable w v := by
  obtain ⟨send,h⟩ := sound.2.2.2 old i owner S
  apply duel_ok (send w) (sound.2.1 _)
  intro x y first
  obtain ⟨reply,h'⟩ := h x y
  apply duel_ok (reply w) (sound.2.2.1 _)
  intro a d second
  have act := h' a d v w sz missing first second
  cases e : p.resolve old i owner x y a d with
  | inl z =>
    rw [e] at act
    exact act
  | inr t =>
    rw [e] at act
    exact success t act.1 act.2

abbrev Report (k : ℕ) := Bool × Fin k → Bool
abbrev Pair (k : ℕ) := Bool → Report k

def key (hash : Bool → I → Fin k) (c : I → Color) (i : I) : Bool × Fin k :=
  let v := decide (c i = .A)
  (v,hash v i)

def rest [DecidableEq I] (all : List I) (hash : Bool → I → Fin k) (c : I → Color) (i : I) :=
  all.filter fun j => decide (c j = paint (key hash c i).1 ∧
    hash (key hash c i).1 j = (key hash c i).2 ∧ j ≠ i)

def repair [DecidableEq I] (all : List I) (hash : Bool → I → Fin k) (c : I → Color)
    (p : Pair k) (i : I) (a : Bool) : Wire I :=
  let m := key hash c i
  gate m.1 (parityWire (rest all hash c i) (twist (p (!m.1) m) a)) (lit i a)

def width (n b : ℕ) := 10*n+4+switchCost b

theorem repair_cost [DecidableEq I] (all : List I) (hash : Bool → I → Fin k) (c : I → Color)
    (p : Pair k) (i : I) (a : Bool) (b : ℕ) :
    (repair all hash c p i a).cost ≤ width all.length b := by
  have size : (rest all hash c i).length ≤ all.length := List.length_filter_le _ _
  change 10*(rest all hash c i).length+2+1+1 ≤ _
  unfold width
  omega

variable [Fintype I]

def cell (hash : Bool → I → Fin k) (c : I → Color) (m : Bool × Fin k) :=
  univ.filter (fun j => c j = paint m.1 ∧ hash m.1 j = m.2)

def speak (hash : Bool → I → Fin k) (c : I → Color) (w : Word I) : Report k :=
  fun m => parity (cell hash c m) (raw w)

open Classical in
noncomputable def completion (hash : Bool → I → Fin k) (c : I → Color) (p : Pair k)
    (v : Bool) (w : Word I) (i : I) :=
  if w i = none then
    if c i = .U then false
    else p (!v) (key hash c i) ^^ parity ((cell hash c (key hash c i)).erase i) (raw w)
  else raw w i

theorem completion_ext (hash : Bool → I → Fin k) (c : I → Color) (p : Pair k)
    (v : Bool) (w : Word I) : Ext w (completion hash c p v w) := by
  intro i x h
  simp [completion,raw,h]

theorem ordinary {hash : Bool → I → Fin k} {c : I → Color} {p : Pair k}
    {v a : Bool} {w : Word I} {i : I}
    (h : completion hash c p v w i = need a v) (hw : w i ≠ none) :
    (lit i a).model.stable w v := by
  rw [completion,if_neg hw] at h
  exact (raw_some hw).trans (congrArg some h)

open Classical in
theorem rest_eq [DecidableEq I] {all : List I} (full : ∀ i, i ∈ all)
    (hash : Bool → I → Fin k) (c : I → Color) (i : I) :
    (rest all hash c i).toFinset = (cell hash c (key hash c i)).erase i := by
  ext j
  simp [rest,cell,full,and_assoc,and_comm,and_left_comm]

theorem member_key {hash : Bool → I → Fin k} {c : I → Color} {i : I}
    (colored : c i ≠ .U) : i ∈ cell hash c (key hash c i) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,rfl⟩
  cases hc : c i <;> simp [key,paint,hc] at colored ⊢

open Classical in
theorem repair_ok [de : DecidableEq I] {all : List I} (full : ∀ i, i ∈ all) (nd : all.Nodup)
    {hash : Bool → I → Fin k} {c : I → Color} {p : Pair k} {v a : Bool} {w : Word I} {i : I}
    (colored : c i ≠ .U) (leg : legal (masks hash c) v w)
    (msg : speak hash c w = p v) (bit : completion hash c p v w i = need a v) :
    (repair all hash c p i a).model.stable w v := by
  have deq : de = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  subst de
  let m := key hash c i
  let M := cell hash c m
  let l := rest all hash c i
  have hi : i ∈ M := member_key colored
  have hm : (m.1,M) ∈ masks hash c := mem_image.mpr ⟨m,mem_univ _,rfl⟩
  have legalM : ∀ j ∈ M, w j = none →
      m.1 = v ∧ ∀ t ∈ M, t ≠ j → w t ≠ none := leg _ hm
  have parityCase (flag : v = m.1 → w i = none) :
      (parityWire l (twist (p (!m.1) m) a)).model.stable w v := by
    have facts : (∀ j ∈ M.erase i, w j ≠ none) ∧
        parity (M.erase i) (raw w) = need (twist (p (!m.1) m) a) v := by
      by_cases hv : v = m.1
      · have he := flag hv
        have h := (legalM i hi he).2
        refine ⟨fun j hj => h j (mem_of_mem_erase hj) (ne_of_mem_erase hj),?_⟩
        rw [completion,if_pos he,if_neg colored,hv] at bit
        rw [hv]
        exact xorel _ _ _ _ bit
      · have known (j) (hj : j ∈ M) : w j ≠ none :=
          fun he => hv (legalM j hj he).1.symm
        refine ⟨fun j hj => known _ (mem_of_mem_erase hj),?_⟩
        have hr : parity M (raw w) = p v m := congrFun msg m
        rw [completion,if_neg (known _ hi)] at bit
        rw [parity_del _ hi,bit] at hr
        rw [← bool_opp hv]
        exact xorel' _ _ _ _ hr
    have eq : l.toFinset = M.erase i := rest_eq full hash c i
    have d : l.Nodup := nd.filter _
    have done := parity_ok d (w := w) (by rw [eq]; exact facts.1) (twist (p (!m.1) m) a)
    rwa [eq,facts.2,need_need] at done
  change (E.gate m.1 _ _).stable w v
  rw [E.stable]
  split
  next =>
    by_cases hw : w i = none
    · exact Or.inl (parityCase fun _ => hw)
    · exact Or.inr (ordinary bit hw)
  next hv =>
    exact ⟨parityCase (fun h => (hv h).elim),
      ordinary bit (fun h => hv (legalM i hi h).1.symm)⟩

abbrev Key (A C : Type) (k : ℕ) := (A → C) × Counter k

def rank (z : Key A C k) := remaining z.2 true + remaining z.2 false

def initial (p : Plan I C U V) (A : Type) (k : ℕ) : Key A C k :=
  (fun _ => p.start,fun _ => ⟨k,Nat.lt_succ_self _⟩)

variable [DecidableEq A]

def child (block : I → A) (z : Key A C k) (s : Bool) (i : I) (new : C) : Key A C k :=
  (Function.update z.1 (block i) new,decrease z.2 s)

def ReqAt (p : Plan I C U V) (b : ℕ) (src : List (Op I))
    (hash : Bool → I → Fin k) (block : I → A) (z : Key A C k) :=
  Task ((source src).nnf true) hash block b (combine block p.color z.1) (remaining z.2)

variable [DecidableEq I]

def literal (p : Plan I C U V) (all : List I) (hash : Bool → I → Fin k)
    (block : I → A) (z : Key A C k) (prev : Key A C k → Wire I)
    (r : Pair k) (i : I) (a : Bool) : Wire I :=
  let c := combine block p.color z.1
  if c i = .U then
    let s := !a
    let move := if 0 < remaining z.2 s then
        reroute p (z.1 (block i)) i (paint s) (fun new => prev (child block z s i new))
      else con (!s)
    gate s move (lit i a)
  else repair all hash c r i a

def visit (p : Plan I C U V) (src : List (Op I)) (all : List I)
    (msgs : List (Report k)) (hash : Bool → I → Fin k)
    (block : I → A) (z : Key A C k) (prev : Key A C k → Wire I) :=
  duel msgs fun x y => copy src (literal p all hash block z prev (fun v => if v then x else y))

variable {p : Plan I C U V} {all : List I} {hash : Bool → I → Fin k} {block : I → A}
  {z : Key A C k} {prev : Key A C k → Wire I} {r : Pair k} {i : I} {a v : Bool}
  {src : List (Op I)} {msgs : List (Report k)} {w : Word I}

omit [Fintype I] in
theorem literal_cost (small : p.Small b) :
    (literal p all hash block z prev r i a).cost ≤ width all.length b := by
  unfold literal
  dsimp only
  split
  · simp only [gate,lit]
    split
    · apply le_trans (Nat.add_le_add_right
        (Nat.add_le_add_right (reroute_cost small _ _ _ _) _) _)
      unfold width
      omega
    · change 1 + 1 + 1 ≤ _
      unfold width
      omega
  · exact repair_cost _ _ _ _ _ _ _

omit [Fintype I] in
theorem visit_cost (small : p.Small b) (hmsgs : msgs.length ≤ 2^(2*k)) :
    (visit p src all msgs hash block z prev).cost ≤
      perVisit k b all.length (2*(src.length+1)) := by
  apply le_trans _ (exch_le hmsgs (le_refl _))
  apply duel_cost
  intro x y
  apply (copy_cost (by unfold width; omega : 3 ≤ width all.length b)
    (fun _ _ => literal_cost small) src).trans
  change 2*src.length*width all.length b+1 ≤ 2*(src.length+1)*width all.length b
  rw [Nat.mul_succ,add_mul]
  have : 3 ≤ width all.length b := by unfold width; omega
  omega

theorem literal_ok (sound : p.Sound b) (full : ∀ i, i ∈ all) (nd : all.Nodup)
    (sup : ∀ t, rank t < rank z → ∀ v w, ReqAt p b src hash block t v w →
      (prev t).model.stable w v)
    (state : ReqAt p b src hash block z v w)
    (msg : speak hash (combine block p.color z.1) w = r v)
    (bit : completion hash (combine block p.color z.1) r v w i = need a v) :
    (literal p all hash block z prev r i a).model.stable w v := by
  let c := combine block p.color z.1
  let s := !a
  unfold literal
  dsimp only
  split
  next freeAt =>
    have hn : group (masks hash c) i = none := by
      cases hg : group (masks hash c) i with
      | none => rfl
      | some m => exact ((free hash c i).mpr freeAt ⟨m.val,m.property,group_some hg⟩).elim
    have own (h : w i = none) : v = s := by
      rw [completion,if_pos h,if_pos freeAt] at bit
      exact zero_side a v bit
    let more : Wire I := if 0 < remaining z.2 s then
      reroute p (z.1 (block i)) i (paint s) (fun new => prev (child block z s i new))
      else con (!s)
    have promote (flag : v = s → w i = none) : more.model.stable w v := by
      unfold more
      split
      next good =>
        let S (w : Word I) := ((stars w).filter fun j => block j = block i).erase i
        apply reroute_ok sound _ _ _ _ S
        · exact card_erase_le.trans (state.1.2.2 (block i))
        · exact not_mem_erase _ _
        · intro new assign keep
          apply sup (child block z s i new)
          · exact Nat.lt_of_succ_le (dec s (remaining z.2) good).le
          · unfold ReqAt
            apply promote_color state hn ⟨own,flag⟩
            · simpa only [child,combine,Function.update_self] using assign
            · intro j hj ne
              simp only [child,combine]
              by_cases same : block j = block i
              · rw [same,Function.update_self]
                exact keep j (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hj,same⟩⟩)
              · rw [Function.update_of_ne same]
      next empty =>
        have ne : v ≠ s := by
          intro hv
          have h := out_room hn (task_state state) (flag hv)
          exact empty (hv ▸ h)
        exact (bool_opp ne).symm
    change (E.gate s more.model (lit i a).model).stable w v
    rw [E.stable]
    split
    next =>
      by_cases hw : w i = none
      · exact Or.inl (promote fun _ => hw)
      · exact Or.inr (ordinary bit hw)
    next hv => exact ⟨promote (fun he => (hv he).elim),ordinary bit (fun h => hv (own h))⟩
  next used => exact repair_ok full nd used (task_state state).2.1 msg bit

theorem visit_ok (sound : p.Sound b) (full : ∀ i, i ∈ all) (nd : all.Nodup)
    (allMsgs : ∀ r, r ∈ msgs)
    (sup : ∀ t, rank t < rank z → ∀ v w, ReqAt p b src hash block t v w →
      (prev t).model.stable w v)
    (state : ReqAt p b src hash block z v w) :
    (visit p src all msgs hash block z prev).model.stable w v := by
  let c := combine block p.color z.1
  apply duel_ok (speak hash c w) (allMsgs _)
  intro x y msg
  let r : Pair k := fun v => if v then x else y
  apply copy_ok (completion hash c r v w)
  · exact state.1.1.2 _ (completion_ext _ _ _ _ _)
  · exact fun _ _ h => literal_ok sound full nd sup state msg h

#print axioms repair_ok
#print axioms reroute_ok
#print axioms literal_ok
#print axioms visit_cost
#print axioms visit_ok

end Hazard.Build
