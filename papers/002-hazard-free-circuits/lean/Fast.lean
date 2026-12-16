import Mask
import Colors
import FirstHash

/-!
The private recoloring protocol and its connection to the fixed-partition
DAG. We use b+1 in the sampling construction. This permits exactly b slots
for each party and a separate public slot for the marked position. Padding
is encoded by none. The desired color of any unmarked slot is recovered
from the reported polynomial at the old parameter.
-/
namespace Hazard.Fast
open Classical Finset Polynomial Recolor
noncomputable section

variable {I A D K J : Type} {k b : ℕ}

theorem slot_budget {q r : ℕ} (hq : q ≤ 32*(b+1)^5) (hr : r ≤ 32*(b+1)^5) :
    (q^r+1)^b ≤ msgSlots b := by
  let m := 32*(b+1)^5
  have large : q^r ≤ 2^(m*m) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (hq.trans (Nat.lt_two_pow_self (n := m)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) hr)
  have step : q^r+1 ≤ 2^(m*m+1) := by
    rw [pow_succ]
    have : 0 < 2^(m*m) := by positivity
    omega
  apply (Nat.pow_le_pow_left step b).trans
  unfold msgSlots
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have pos : 1 ≤ (b+1)^10 := Nat.one_le_pow _ _ (by omega)
  calc
    (m*m+1)*b ≤ (1024*(b+1)^10+2*(b+1)^10)*(b+1) := by
      have hm : m*m = 1024*(b+1)^10 := by unfold m; ring
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- Fill unused private slots with i. Only the slot coverage matters. -/
theorem list_slots (S : Word I → Finset I) (i : I) (b : ℕ) :
    ∃ pos : Word I → Fin b → I, ∀ w, (S w).card ≤ b → ∀ j ∈ S w, ∃ t, pos w t = j := by
  have make (w : Word I) : ∃ f : Fin b → I, (S w).card ≤ b → ∀ j ∈ S w, ∃ t, f t = j := by
    by_cases h : (S w).card ≤ b
    · have h' : Fintype.card ↥(S w) ≤ Fintype.card (Fin b) := by simpa using h
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h'
      refine ⟨Function.extend g Subtype.val (fun _ => i),?_⟩
      intro _ j hj
      let z : ↥(S w) := ⟨j,hj⟩
      exact ⟨g z,g.injective.extend_apply Subtype.val _ z⟩
    · exact ⟨fun _ => i,fun hc => (h hc).elim⟩
  choose pos cover using make
  exact ⟨pos,cover⟩

/-- Validation is performed on each speaker's message separately.
For an invalid transcript the gate is a constant on the surviving side. -/
theorem checked_exchange [Fintype J] {B : Finset (E I)} {R : Req I}
    (msg : Word I → J) (Valid : Bool → J → Prop)
    (honest : ∀ v w, R v w → Valid v (msg w))
    (ok : ∀ a b, Valid true a → Valid false b →
      Can B (fun v w => R v w ∧ msg w = (if v then a else b)) 0) :
    Can B R (exchange (Fintype.card J) 1) := by
  apply reveal_two msg
  intro a b
  by_cases ha : Valid true a
  · by_cases hb : Valid false b
    · exact (ok a b ha hb).limit (by decide)
    apply can_con true
    intro v w h
    cases v
    · have eq : msg w = b := h.2
      exact (hb (eq ▸ honest false w h.1)).elim
    · rfl
  · apply can_con false
    intro v w h
    cases v
    · rfl
    · have eq : msg w = a := h.2
      exact (ha (eq ▸ honest true w h.1)).elim

abbrev Slot (b : ℕ) := Option (Bool × Fin b)
abbrev Coeffs (K : Type) (b : ℕ) := Fin (2*(b+1)^3+1) → K
abbrev Report (K : Type) (b : ℕ) := Fin b → Option (Coeffs K b)

theorem slot_count (b : ℕ) : Fintype.card (Slot b) ≤ 2*(b+1) := by
  simp only [Slot,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

variable [Field K]

def unpack (c : Coeffs K b) : K[X] :=
  ((degreeLTEquiv K (2*(b+1)^3+1)).symm c).val

def pack (b : ℕ) (p : K[X]) : Coeffs K b := fun i => p.coeff i.val

theorem unpack_low (c : Coeffs K b) : (unpack c).natDegree ≤ 2*(b+1)^3 := by
  by_cases zero : unpack c = 0
  · simp [zero]
  apply Nat.le_of_lt_succ
  exact (natDegree_lt_iff_degree_lt zero).mpr (mem_degreeLT.mp
    ((degreeLTEquiv K (2*(b+1)^3+1)).symm c).property)

theorem unpack_pack {p : K[X]} (deg : p.natDegree ≤ 2*(b+1)^3) : unpack (pack b p) = p := by
  have h : p ∈ degreeLT K (2*(b+1)^3+1) := mem_degreeLT.mpr
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le deg)))
  exact congrArg Subtype.val ((degreeLTEquiv K (2*(b+1)^3+1)).symm_apply_apply ⟨p,h⟩)

def Valid (nodes : Slot b → K) (pm : K[X]) (v : Bool) (x : Report K b) : Prop :=
  ∀ t c, x t = some c →
    (unpack c).eval (nodes (some (v,t))) ≠ pm.eval (nodes (some (v,t)))

theorem elim_low {T : Type} {n : ℕ} (p : K[X]) (f : T → K[X])
    (hp : p.natDegree ≤ n) (hf : ∀ c, (f c).natDegree ≤ n) (a : Option T) :
    (a.elim p f).natDegree ≤ n := by
  cases a with
  | none => exact hp
  | some c => exact hf c

variable [Fintype K] [Fintype J]

/-- The selected parameter and map depend only on public data. A missing
slot repeats the public marked polynomial and requests its new color.
A present slot must pass the announced separation test. -/
theorem public_choice (large : 16*(b+1)^5 < Fintype.card K)
    (maps : J → K → Color) (cov : Covers (b+1) maps)
    (old : J) (owner : Color) (nodes : Slot b → K)
    (pm : K[X]) (low : pm.natDegree ≤ 2*(b+1)^3)
    (msg : Bool → Report K b) (valid : ∀ v, Valid nodes pm v (msg v)) :
    ∃ t j, maps j (pm.eval t) = owner ∧
      ∀ v r c, msg v r = some c →
        maps j ((unpack c).eval t) = maps old ((unpack c).eval (nodes none)) := by
  let codes : Slot b → Option (Coeffs K b) := fun x =>
    match x with | none => none | some (v,r) => msg v r
  let p (x : Slot b) : K[X] := (codes x).elim pm (unpack (K := K) (b := b))
  let want (x : Slot b) : Color := (codes x).elim owner
    (fun c => maps old ((unpack c).eval (nodes none)))
  have deg (x) : (p x).natDegree ≤ 2*(b+1)^3 :=
    elim_low pm (unpack (K := K) (b := b)) low (unpack_low (b := b)) (codes x)
  have neq (x : Slot b) (c : Coeffs K b) (hc : codes x = some c) : unpack c ≠ pm := by
    intro he
    cases x with
    | none => exact Option.noConfusion (show none = some c from hc)
    | some a => exact valid a.1 a.2 c hc (congrArg (eval (nodes (some a))) he)
  have sep (x y) (hn : want x ≠ want y) (he : p x = p y) : False := by
    unfold p at he
    unfold want at hn
    cases hx : codes x <;> cases hy : codes y <;> simp only [hx,hy,Option.elim] at he hn
    · exact hn rfl
    · exact neq y _ hy he.symm
    · exact neq x _ hx he
    · exact hn (by rw [he])
  obtain ⟨_,_,t,j,_,hj⟩ := first_good large (slot_count b) p want deg sep maps cov
    (Fintype.equivFin K) (Fintype.equivFin J)
  refine ⟨t,j,hj.1 none,?_⟩
  intro v r c hc
  have h : codes (some (v,r)) = some c := hc
  simpa only [p,want,h,Option.elim] using hj.1 (some (v,r))

theorem report_size {K : Type} [Fintype K] (small : Fintype.card K ≤ 32*(b+1)^5) :
    Fintype.card (Report K b) ≤ msgSlots b := by
  simp only [Report,Coeffs,Fintype.card_fun,Fintype.card_fin,Fintype.card_option]
  apply slot_budget small
  have le : (b+1)^3 ≤ (b+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 1 ≤ (b+1)^3 := Nat.one_le_pow _ _ (by omega)
  omega

theorem point_size {K : Type} [Fintype K] [Fintype D]
    (small : Fintype.card K ≤ 32*(b+1)^5) (dim : Fintype.card D ≤ b+1) :
    Fintype.card (Fin b → D → K) ≤ msgSlots b := by
  simp only [Fintype.card_fun,Fintype.card_fin]
  apply (Nat.pow_le_pow_left (Nat.le_succ _) b).trans
  apply slot_budget small
  have := Nat.le_self_pow (by decide : 5 ≠ 0) (b+1)
  omega

def colorAt (name : I → Name D) (maps : J → K → Color)
    (pair : (D → K) × J) (i : I) := maps pair.2 (atPoint (name i) pair.1)

/-- For each other position send a separating point first, then its
coefficients along the public interpolant. Both phases are private
announcements. The continuation is called on a single shared index. -/
theorem private_switch [Fintype D]
    (large : 16*(b+1)^5 < Fintype.card K) (small : Fintype.card K ≤ 32*(b+1)^5)
    (dim : Fintype.card D ≤ b+1)
    (name : I → Name D) (length : ∀ i, ∀ r ∈ name i, r.length ≤ (b+1)^2)
    (diff : ∀ i j, i ≠ j → ∃ z : D → K, atPoint (name i) z ≠ atPoint (name j) z)
    (maps : J → K → Color) (cov : Covers (b+1) maps) :
    Switch b (colorAt name maps) := by
  rintro ⟨z₀,old⟩ i owner S R B size cont
  obtain ⟨pos,listing⟩ := list_slots S i b
  have witness (j : I) : ∃ z : D → K, j ≠ i → atPoint (name j) z ≠ atPoint (name i) z := by
    by_cases ne : j = i
    · exact ⟨z₀,fun h => (h ne).elim⟩
    obtain ⟨z,h⟩ := diff j i ne
    exact ⟨z,fun _ => h⟩
  choose z sep using witness
  have nroom : Fintype.card (Slot b) ≤ Fintype.card K := by
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (b+1)
    exact (slot_count b).trans (by omega)
  obtain ⟨nodes⟩ := Function.Embedding.nonempty_of_card_le nroom
  let send (w : Word I) (r : Fin b) := z (pos w r)
  apply Can.limit _ (exch_le (point_size small dim) (exch_le (report_size small) (le_refl 1)))
  apply reveal_two send
  intro x y
  let pts : Slot b → D → K := fun a => match a with
    | none => z₀
    | some (v,r) => (if v then x else y) r
  obtain ⟨curve,hit,low⟩ := curve_exists (slot_count b) nodes pts
  let line (j : I) := along (name j) curve
  have deg (j) : (line j).natDegree ≤ 2*(b+1)^3 := along_degree _ _ (length j) low
  let announce (w : Word I) : Report K b := fun r =>
    if pos w r = i then none else some (pack b (line (pos w r)))
  apply checked_exchange announce (Valid nodes (line i))
  · intro v w h r c eq
    unfold announce at eq
    split at eq
    next => contradiction
    next different =>
      obtain rfl := Option.some.inj eq
      rw [unpack_pack (deg (pos w r))]
      have hh : point curve (nodes (some (v,r))) = z (pos w r) :=
        (hit (some (v,r))).trans (congrFun h.2.symm r)
      unfold line
      rw [along_eval,along_eval,hh]
      exact sep (pos w r) different
  · intro a d ha hd
    let msg (v : Bool) := if v then a else d
    have valid (v : Bool) : Valid nodes (line i) v (msg v) := by
      cases v
      · exact hd
      · exact ha
    obtain ⟨t,j,marked,rest⟩ :=
      public_choice large maps cov old owner nodes (line i) (deg i) msg valid
    apply (cont (point curve t,j)).weaken
    intro v w h
    refine ⟨h.1.1,?_,?_⟩
    · exact (congrArg (maps j) (along_eval (name i) curve t).symm).trans marked
    · intro l hl
      obtain ⟨r,hr⟩ := listing w (size v w h.1.1).1 l hl
      have ne : l ≠ i := fun e => (size v w h.1.1).2 (e ▸ hl)
      have got : msg v r = some (pack b (line l)) := by
        have eq : announce w = msg v := h.2
        rw [← eq]
        unfold announce
        rw [hr,if_neg ne]
      have same := rest v r _ got
      rw [unpack_pack (deg l)] at same
      unfold line at same
      rw [along_eval,along_eval,hit] at same
      exact same

theorem encoded_length {S : Type} (terms : S → List D)
    (bound : ∀ s, (terms s).length ≤ b) (bits : Finset S) :
    ∀ t ∈ encode terms bits, t.length ≤ b := by
  intro t ht
  obtain ⟨s,_,rfl⟩ := mem_image.mp ht
  exact bound s

variable [Fintype I] [Fintype A] [DecidableEq A]

theorem fixed_over_field (K : Type) [Field K] [Fintype K]
    (e : E I) (hash : Bool → I → Fin k) (block : I → A)
    (hb : 1 ≤ b+1) (sz : Fintype.card I ≤ 2^(2^(b+1)))
    (lo : 16*(b+1)^5 < Fintype.card K) (hi : Fintype.card K ≤ 32*(b+1)^5) :
    Can ∅ (Fixed e hash block b) (fixedCost k b (Fintype.card I) (Fintype.card A) e.size) := by
  obtain ⟨r,rb,low,high⟩ := slots hb
  obtain ⟨F,u,bound,cov⟩ := small_cover K (b+1)
  have n : Fintype.card (Fin (2^(b+1))) ≤ Fintype.card (Fin r → Fin (b+1+1)) := by
    simpa [Fintype.card_fun] using low
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le n
  let terms := fun s => word r (v s)
  have length (s) : (terms s).length ≤ (b+1)^2 :=
    (word_len _ _).trans (by rw [sq]; exact Nat.mul_le_mul_right _ rb)
  have inj : Function.Injective (fun i => exponents (terms i)) :=
    (word_injective (b+1) r).comp v.injective
  obtain ⟨bits⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using sz : Fintype.card I ≤ Fintype.card (Finset (Fin (2^(b+1)))))
  let name (i : I) := encode terms (bits i)
  have short (i) : ∀ t ∈ name i, t.length ≤ (b+1)^2 := encoded_length terms length (bits i)
  have diff := witnesses lo name short (distinct_names terms inj bits bits.injective)
  have sw := private_switch lo hi (by simpa using rb : Fintype.card (Fin r) ≤ b+1)
    name short diff (fun j : ↥F => j.val) cov
  refine fixed_with_switch e hash block ?_ (fun _ => 0,⟨_,u⟩) (fun _ => rfl) sw
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    show 37*(b+1) = 20*(b+1) + 17*(b+1) by ring,pow_add]
  exact Nat.mul_le_mul (point_bound hb hi high) (bound.trans (maps_bound hb hi))

/-- The compilation for a fixed transcript of the initial hash and
partition. No assumptions remain about the existence of a field,
polynomial names, maps, private strategies or successor circuits. -/
theorem fixed_partition (e : E I) (hash : Bool → I → Fin k) (block : I → A)
    (hb : 1 ≤ b) (sz : Fintype.card I ≤ 2^(2^b)) :
    Can ∅ (fun v w => Root e k v w ∧ Set.InjOn (hash v) ↑(stars w) ∧
      ∀ a, ((stars w).filter fun i => block i = a).card ≤ b)
      (fixedCost k b (Fintype.card I) (Fintype.card A) e.size) := by
  obtain ⟨r,lo,he,hi⟩ := Hash.binary_field_size (16*(b+1)^5) (by positivity)
  let K := GaloisField 2 (r+1)
  letI : Fintype K := Fintype.ofFinite K
  have room : 16*(b+1)^5 < Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
  have small : Fintype.card K ≤ 32*(b+1)^5 := by
    rw [← Nat.card_eq_fintype_card,he]
    omega
  have sz' := sz.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ b)))
  exact fixed_over_field K e hash block (hb.trans (Nat.le_succ b)) sz' room small

#print axioms slot_budget
#print axioms public_choice
#print axioms private_switch
#print axioms fixed_partition

end
end Hazard.Fast
