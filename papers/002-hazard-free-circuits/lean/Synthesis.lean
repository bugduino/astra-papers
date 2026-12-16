import Question
import Bank
import FastBound

/-!
Run the dynamic program for all public initial announcements. The
hash and partition lists, permitted color indices and local menu are
public input. The source and output use actual input, constant, NOT,
AND and OR gates. All parity and state indices are generated here.
-/
namespace Hazard.Build
open Fast Emit Recolor
variable {I C U V T : Type} {n k b : ℕ}

def functions [DecidableEq T] (values : List C) (zero : C) : List T → List (T → C)
  | [] => [fun _ => zero]
  | x :: xs =>
    let tail := functions values zero xs
    (values ×ˢ tail).map fun p => Function.update p.2 x p.1

theorem functions_length [DecidableEq T] (values : List C) (zero : C) (xs : List T) :
    (functions values zero xs).length = values.length^xs.length := by
  induction xs with
  | nil => simp [functions]
  | cons x xs ih =>
    rw [functions,List.length_map,List.length_product,ih,List.length_cons,pow_succ']

theorem functions_full [DecidableEq T] {values : List C} (zero : C) {xs : List T}
    (vals : ∀ c, c ∈ values) (full : ∀ x, x ∈ xs) (f : T → C) :
    f ∈ functions values zero xs := by
  have work (l : List T) : ∃ g ∈ functions values zero l, ∀ t ∈ l, g t = f t := by
    induction l with
    | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
    | cons x xs ih =>
      obtain ⟨g,hg,ok⟩ := ih
      refine ⟨_,List.mem_map.mpr ⟨(f x,g),List.mem_product.mpr ⟨vals _,hg⟩,rfl⟩,?_⟩
      intro t ht
      by_cases he : t = x
      · subst t
        exact Function.update_self _ _ _
      rw [Function.update_of_ne he]
      exact ok t ((List.mem_cons.mp ht).resolve_left he)
  obtain ⟨g,hg,ok⟩ := work xs
  rwa [show f = g from funext (fun t => (ok t (full t)).symm)]

def reports (k : ℕ) : List (Report k) :=
  functions [false,true] false ([false,true] ×ˢ List.finRange k)

theorem reports_full (r : Report k) : r ∈ reports k := by
  apply functions_full
  · intro x
    cases x <;> simp
  · rintro ⟨x,y⟩
    exact List.mem_product.mpr ⟨by cases x <;> simp,List.mem_finRange _⟩

theorem reports_size (k : ℕ) : (reports k).length ≤ 2^(2*k) := by
  simp [reports,functions_length,two_mul]

def states (cs : List C) (start : C) (m k : ℕ) : List (Key (Fin m) C k) :=
  functions cs start (List.finRange m) ×ˢ
    functions (List.finRange (k+1)) 0 [false,true]

theorem states_full {cs : List C} (start : C) (m k : ℕ) (all : ∀ c, c ∈ cs)
    (t : Key (Fin m) C k) : t ∈ states cs start m k := by
  apply List.mem_product.mpr
  exact ⟨functions_full _ all List.mem_finRange _,
    functions_full _ List.mem_finRange (by intro x; cases x <;> simp) _⟩

theorem states_size {cs : List C} (start : C) (m k : ℕ)
    (bound : cs.length ≤ 2^(37*(b+1))) :
    (states cs start m k).length ≤ (2^(37*(b+1)))^(Fintype.card (Fin m)) * (k+1)^2 := by
  simp only [states,List.length_product,functions_length,List.length_finRange,
    List.length_cons,List.length_nil,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound m)

abbrev Hashes (n k : ℕ) := Fin n → Fin k
abbrev Blocks (n k b : ℕ) := Fin n → Fin (Packing.blockLimit k b)
structure Schedule (n k b : ℕ) where
  hashes : List (Hashes n k)
  parts : Hashes n k → List (Blocks n k b)

def Schedule.Valid (s : Schedule n k b) : Prop :=
  (∀ S : Finset (Fin n), S.card ≤ k → ∃ f ∈ s.hashes, Set.InjOn f ↑S) ∧
  (∀ f, ∀ S : Finset (Fin n), S.card ≤ k →
    ∃ p ∈ s.parts f, ∀ t, Packing.loadAt p S t ≤ b) ∧
  (∀ f, ∀ p ∈ s.parts f, ∀ S : Finset (Fin n), Set.InjOn f ↑S →
    ∀ t, Packing.loadAt p S t ≤ b)

def Schedule.Small (s : Schedule n k b) : Prop :=
  s.hashes.length ≤ Packing.hashLimit n k ∧
    ∀ f, (s.parts f).length ≤ 2^(k+(k/b+1)) * 2^(48*k)

def synth [DecidableEq C] (s : Schedule n k b) (p : Plan (Fin n) C U V)
    (cs : List C) (src : List (Op (Fin n))) : Wire (Fin n) :=
  let keys := states cs p.start (Packing.blockLimit k b) k
  let parityReports := reports k
  let inputs := List.finRange n
  duel s.hashes fun f g => join false
    (fun part => fixed p src inputs parityReports keys (fun v => if v then f else g) part)
    (s.parts f)

theorem join_cases {s : Bool} {v : Bool} {w : Word I} {f : T → Wire I} {xs : List T}
    (pos : v = s → ∃ j ∈ xs, (f j).model.stable w v)
    (neg : v ≠ s → ∀ j ∈ xs, (f j).model.stable w v) :
    (join s f xs).model.stable w v := by
  induction xs with
  | nil =>
    apply Eq.symm
    apply bool_opp
    intro he
    obtain ⟨_,mem,_⟩ := pos he
    contradiction
  | cons j xs ih =>
    change (E.gate s (f j).model (join s f xs).model).stable w v
    rw [E.stable]
    split
    next hv =>
      obtain ⟨x,hx,h⟩ := pos hv
      rcases List.mem_cons.mp hx with rfl|mem
      · exact Or.inl h
      · exact Or.inr (ih (fun _ => ⟨_,mem,h⟩) (fun ne => (ne hv).elim))
    next hv =>
      exact ⟨neg hv _ List.mem_cons_self,ih (fun e => (hv e).elim)
        (fun _ _ h => neg hv _ (List.mem_cons_of_mem _ h))⟩

variable [DecidableEq C] {s : Schedule n k b} {p : Plan (Fin n) C U V}
  {cs : List C} {src : List (Op (Fin n))}

theorem synth_model (valid : s.Valid) (sound : p.Sound b) (complete : ∀ c, c ∈ cs)
    {w : Word (Fin n)} {v : Bool} (req : Root ((source src).nnf true) k v w) :
    (synth s p cs src).model.stable w v := by
  obtain ⟨j,hj,inj⟩ := valid.1 (stars w) req.1
  apply duel_ok j hj
  intro f g he
  apply join_cases
  · intro hv
    subst v
    obtain ⟨part,hpart,small⟩ := valid.2.1 f (stars w) req.1
    refine ⟨part,hpart,?_⟩
    apply fixed_model sound List.mem_finRange (List.nodup_finRange _) reports_full
      (states_full _ _ _ complete)
    subst j
    exact ⟨req,inj,small⟩
  · intro hv part hpart
    apply fixed_model sound List.mem_finRange (List.nodup_finRange _) reports_full
      (states_full _ _ _ complete)
    cases v
    · contradiction
    · subst j
      exact ⟨req,inj,valid.2.2 f part hpart _ inj⟩

theorem synth_safe (valid : s.Valid) (sound : p.Sound b) (complete : ∀ c, c ∈ cs)
    (src : List (Op (Fin n))) :
    Safe k (source src).eval (synth s p cs src).net := by
  let out := synth s p cs src
  have force (w : Word (Fin n)) (v : Bool) (bound : (stars w).card ≤ k)
      (stable : ∀ x, Ext w x → (source src).eval x = v) : out.model.stable w v := by
    apply synth_model valid sound complete
    refine ⟨bound,fun x he => ?_⟩
    rw [Circuit.nnf_correct,stable _ he]
    rfl
  have corr (x : Fin n → Bool) : out.model.eval x = (source src).eval x := by
    let w : Word (Fin n) := fun i => some (x i)
    have ext : Ext w x := fun _ _ h => Option.some.inj h
    apply stable_sound _ w x _ ext
    apply force w _ (by simp [stars,w])
    intro y hy
    rw [show y = x from funext (fun i => hy i _ rfl)]
  change Safe _ _ out.net
  rw [out.correct]
  refine ⟨funext (fun x => (out.model.realize_eval x).trans (corr x)),?_⟩
  intro w bound v
  rw [E.realize_run]
  refine ⟨fun h x hx => ?_,force w v bound⟩
  rw [← corr x]
  exact stable_sound _ w x _ hx h

theorem grouped {l q : ℕ} (size : l ≤ 2^(k+(k/b+1)) * 2^(48*k)) :
    l*(q+1)+1 ≤ Packing.partitionCost k b q := by
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) 1).trans
  unfold Packing.partitionCost
  rw [mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem grouped_extra {l q : ℕ} (size : l ≤ 2^(k+(k/b+1)) * 2^(48*k)) :
    l*(1+q+1)+1 ≤ 2*Packing.partitionCost k b q := by
  have h := grouped (q := q) size
  apply le_trans _ (Nat.mul_le_mul_left 2 h)
  rw [show l*(1+q+1)+1 = l*(q+1)+1+l by ring]
  have : l ≤ l*(q+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

theorem exchange_double (m q : ℕ) : exchange m (2*q) ≤ 2*exchange m q := by
  unfold exchange
  simp only [mul_add,mul_one]
  rw [show m*(m*(2*q)) = 2*(m*(m*q)) by ring]
  omega

theorem synth_cost (small : s.Small) (menu : p.Small b)
    (indices : cs.length ≤ 2^(37*(b+1))) (src : List (Op (Fin n))) :
    (synth s p cs src).cost ≤
      exchange (Packing.hashLimit n k) (Packing.partitionCost k b
        (fixedCost k b n (Packing.blockLimit k b) (2*(src.length+1)))) := by
  apply le_trans _ (exch_le small.1 (le_refl _))
  apply duel_cost
  intro f g
  apply le_trans _ (grouped (small.2 f))
  apply join_cost
  intro part
  have h := fixed_cost (hash := fun v => if v then f else g) (block := part)
    (all := List.finRange n) (src := src) menu (reports_size k)
    (states_size p.start _ k indices)
  rwa [List.length_finRange,Fintype.card_fin] at h

open Classical in
theorem synth_nodes (small : s.Small) (menu : p.Small b)
    (indices : cs.length ≤ 2^(37*(b+1))) (complete : ∀ c, c ∈ cs) (src : List (Op (Fin n))) :
    (synth s p cs src).net.size ≤
      2*exchange (Packing.hashLimit n k) (Packing.partitionCost k b
        (fixedCost k b n (Packing.blockLimit k b) (2*(src.length+1))))+n := by
  rw [Wire.correct]
  apply E.realize_size _ |>.trans
  rw [Fintype.card_fin]
  apply Nat.add_le_add_right
  have ext (x : E (Fin n)) : x.size = x.extra ∅ := by simp [E.size,E.extra]
  rw [ext]
  apply le_trans _ (exchange_double _ _)
  apply le_trans _ (exch_le small.1 (le_refl _))
  apply duel_extra
  intro f g
  apply le_trans _ (grouped_extra (small.2 f))
  apply join_extra
  intro part
  let m := Packing.blockLimit k b
  let keys := states cs p.start m k
  let hash := fun v : Bool => if v then f else g
  obtain ⟨B,hB,paid⟩ := levels_bank (step := visit p src (List.finRange n) (reports k) hash part)
    (fun _ _ old _ => visit_extra menu (reports_size k) old)
    (states_full p.start m k complete) (2*k+1)
  apply (extra_le_size _ _).trans
  apply (Finset.card_le_card (paid (initial p (Fin m) k))).trans
  have count := states_size p.start m k indices
  rw [Fintype.card_fin] at count
  rw [List.length_finRange] at hB
  exact hB.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)) _)

/-- A single exponent works uniformly over the public schedules and
all sources. The fee counts signed allocations and includes the public
resolver at each recoloring leaf as one operation. -/
theorem uniform_cost :
    ∃ d : ℕ, ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      ∀ (T X Y : Type) [DecidableEq T] (schedule : Schedule n k (Packing.width n))
      (plan : Plan (Fin n) T X Y) (indices : List T) (src : List (Op (Fin n))),
      schedule.Small → plan.Small (Packing.width n) →
      indices.length ≤ 2^(37*(Packing.width n+1)) → (∀ c, c ∈ indices) →
      let h := synth schedule plan indices src
      let budget := 2^(d*k)*(n+1)^d*(src.length+1)
      h.cost ≤ budget ∧ h.net.size ≤ budget := by
  obtain ⟨a,ha⟩ := Packing.total_bound
  refine ⟨a+4,?_⟩
  intro n k hk hn T X Y inst schedule plan indices src sm pm ic complete
  have fee := synth_cost sm pm ic src
  have nodes := synth_nodes sm pm ic complete src
  have h := ha n k (2*(src.length+1)) hk hn
  let A := 2^(a*k)*(n+1)^a
  have pos : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  have pow : 16 ≤ 2^(4*k) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ 4*k by omega)
  have both : 2*Packing.total n k (2*(src.length+1))+n ≤
      2^((a+4)*k)*(n+1)^(a+4)*(src.length+1) := by
    calc
      _ ≤ 2*(A*(3*(src.length+1))) + A*(n+1)*(src.length+1) := by
        apply Nat.add_le_add (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (by omega))))
        exact ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ pos)).trans
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      _ = A*(6+(n+1))*(src.length+1) := by ring
      _ ≤ A*(2^(4*k)*(n+1)^4)*(src.length+1) := by
        have hn4 : n+1 ≤ (n+1)^4 := Nat.le_self_pow (by decide) _
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact le_trans (by omega : 6+(n+1) ≤ 16*(n+1)^4) (Nat.mul_le_mul_right _ pow)
      _ = _ := by unfold A; rw [add_mul,pow_add,pow_add]; ring
  exact ⟨(fee.trans (by omega : Packing.total n k (2*(src.length+1)) ≤
      2*Packing.total n k (2*(src.length+1))+n)).trans both,nodes.trans both⟩

#print axioms synth_safe
#print axioms synth_nodes
#print axioms uniform_cost
end Hazard.Build
