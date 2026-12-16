import Synthesis
import Public

/-!
Interface to the finite preprocessing data. The generator enumerates
all polynomial reports, map indices, parity reports and states. It takes
a public initial schedule, enumerations of three small sets (variable
indices, field, map family), interpolation nodes and the polynomial name
system. The existence proofs supply instances of these data for every
admissible n,k. They do not account for the work of producing the data.
-/
namespace Hazard.Build
open Finset Fast Recolor Emit
variable {n k b : ℕ}

open Packing in
theorem relabel_load {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B)
    (p : Fin n → A) (s : Finset (Fin n)) (small : ∀ a, loadAt p s a ≤ b) :
    ∀ a, loadAt (fun x => e (p x)) s a ≤ b := by
  intro a
  by_cases h : ∃ t, e t = a
  · obtain ⟨t,rfl⟩ := h
    apply le_trans _ (small t)
    apply card_le_card
    intro x hx
    obtain ⟨m,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,e.injective eq⟩
  have empty : (s.filter fun x => e (p x) = a) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro x hx
    exact h ⟨p x,(mem_filter.mp hx).2⟩
  unfold loadAt
  rw [empty,card_empty]
  exact Nat.zero_le _

open Packing Classical in
theorem schedules_exist (hk : 1 ≤ k) (hn : k ≤ n) (hb : 1 ≤ b) (sz : n ≤ 2^(2^b)) :
    ∃ s : Schedule n k b, s.Valid ∧ s.Small := by
  obtain ⟨L,F,⟨lo,_⟩,hF,good⟩ := Hash.perfect_hash n k hk hn
  have sm : L ≤ 2*n := by
    have := Nat.lt_two_pow_self (n := L-1)
    omega
  have count : F.card ≤ hashLimit n k := by
    apply hF.trans
    unfold hashLimit
    gcongr
  choose H hH using local_maps hb sz
  let T := Σ v : Profile k b, Choices H v
  have limit : Fintype.card T ≤ 2^(k+(k/b+1)) * 2^(48*k) := by
    rw [Fintype.card_sigma]
    apply le_trans _ (Nat.mul_le_mul_right _ (profiles k b))
    simpa using sum_le_card_nsmul (univ : Finset (Profile k b))
      (fun v => Fintype.card (Choices H v)) (2^(48*k)) (fun v _ => choices_count H hH v)
  have incl (v : Profile k b) : Nonempty (Parts v ↪ Fin (blockLimit k b)) :=
    Function.Embedding.nonempty_of_card_le ((parts_count v hb).trans (by simp [blockLimit]))
  let idx (v) := Classical.choice (incl v)
  let part (f : Hashes n k) (t : T) : Blocks n k b :=
    fun x => idx t.1 (divide (coarse b f) t.2 x)
  let ps (f) := (univ : Finset T).toList.map (part f)
  refine ⟨⟨F.toList,ps⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · intro S hs
    obtain ⟨h,hh,inj⟩ := good S hs
    exact ⟨h,mem_toList.mpr hh,inj⟩
  · intro f S hs
    let a := coarse b f
    let v := profileOf a S hs
    obtain ⟨c,hc⟩ := bob a S H hH v (fun _ => rfl)
    exact ⟨_,List.mem_map.mpr ⟨⟨v,c⟩,mem_toList.mpr (mem_univ _),rfl⟩,
      relabel_load (idx v) _ _ hc⟩
  · intro f p hp S inj
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact relabel_load (idx t.1) _ _ (alice f S inj hb t.2)
  · simpa only [length_toList] using count
  · intro f
    simpa only [ps,List.length_map,length_toList,card_univ] using limit

namespace Public
variable {I K J D : Type}

/-- Finite data shared by all instances of the local resolver. -/
structure Data (I K J D : Type) (b : ℕ) where
  name : I → Name D
  maps : J → K → Color
  start : J
  nodes : Slot b ↪ K
  fieldList : List K
  mapList : List J
  dims : List D

variable [Field K] [DecidableEq K] [DecidableEq D]

def values (d : Data I K J D b) := functions d.fieldList 0 d.dims

def sends (d : Data I K J D b) : List (Points D K b) :=
  functions (values d) (fun _ => 0) (List.finRange b)

def coefficients {L : Type} (vals : List L) (zero : L) (m : ℕ) :=
  let coeffs := functions vals zero (List.finRange m)
  none :: coeffs.map some

theorem coefficients_length {L : Type} (vals : List L) (zero : L) (m : ℕ) :
    (coefficients vals zero m).length = vals.length^m+1 := by
  simp only [coefficients,List.length_cons,List.length_map,functions_length,List.length_finRange]

def replies (d : Data I K J D b) : List (Fast.Report K b) :=
  functions (coefficients d.fieldList 0 (2*(b+1)^3+1)) none (List.finRange b)

def indices (d : Data I K J D b) := values d ×ˢ d.mapList

def menu (d : Data I K J D b) :=
  plan d.name d.maps d.nodes (d.fieldList ×ˢ d.mapList) d.start (sends d) (replies d)

variable [Fintype K] [Fintype D] [Fintype J]

structure Adequate (d : Data I K J D b) : Prop where
  large : 16*(b+1)^5 < Fintype.card K
  small : Fintype.card K ≤ 32*(b+1)^5
  dimsBound : Fintype.card D ≤ b+1
  pointsBound : (Fintype.card K)^(Fintype.card D) ≤ 2^(20*(b+1))
  mapsBound : Fintype.card J ≤ 2^(17*(b+1))
  names : ∀ i, ∀ r ∈ d.name i, r.length ≤ (b+1)^2
  separate : ∀ i j, i ≠ j → ∃ z : D → K, atPoint (d.name i) z ≠ atPoint (d.name j) z
  cover : Covers (b+1) d.maps
  blank : ∀ z, d.maps d.start z = .U
  allField : ∀ z, z ∈ d.fieldList
  allMaps : ∀ j, j ∈ d.mapList
  allDims : ∀ i, i ∈ d.dims
  nf : d.fieldList.Nodup
  nm : d.mapList.Nodup
  nd : d.dims.Nodup

variable {d : Data I K J D b}

omit [DecidableEq K] in
theorem values_all (ok : Adequate d) : ∀ x, x ∈ values d :=
  functions_full _ ok.allField ok.allDims

omit [DecidableEq K] in
theorem indices_all (ok : Adequate d) : ∀ x, x ∈ indices d :=
  fun _ => List.mem_product.mpr ⟨values_all ok _,ok.allMaps _⟩

theorem opts {T : Type} {xs : List T} (full : ∀ t, t ∈ xs) :
    ∀ x : Option T, x ∈ none :: xs.map some := by
  intro x
  cases x with
  | none => exact List.mem_cons_self
  | some t => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,full _,rfl⟩)

theorem menu_sound [DecidableEq I] (ok : Adequate d) : (menu d).Sound b := by
  apply plan_sound ok.large d.name ok.names ok.separate d.maps ok.cover
  · intro t
    exact List.mem_product.mpr ⟨ok.allField _,ok.allMaps _⟩
  · exact ok.blank
  · exact functions_full _ (values_all ok) List.mem_finRange
  · exact functions_full _ (opts (functions_full _ ok.allField List.mem_finRange)) List.mem_finRange

omit [DecidableEq K] in
theorem index_bound (ok : Adequate d) : (indices d).length ≤ 2^(37*(b+1)) := by
  rw [indices,List.length_product,values,functions_length,
    show 37*(b+1) = 20*(b+1)+17*(b+1) by ring,pow_add]
  apply Nat.mul_le_mul _ (ok.nm.length_le_card.trans ok.mapsBound)
  apply le_trans _ ok.pointsBound
  exact (Nat.pow_le_pow_left ok.nf.length_le_card _).trans
    (Nat.pow_le_pow_right (by have := ok.large; omega) ok.nd.length_le_card)

theorem menu_numbers {q r : ℕ} (size : q ≤ 32*(b+1)^5) (dim : r ≤ b+1) :
    (q^r)^b ≤ msgSlots b ∧ (q^(2*(b+1)^3+1)+1)^b ≤ msgSlots b := by
  have fifth := Nat.le_self_pow (by decide : 5 ≠ 0) (b+1)
  have le : (b+1)^3 ≤ (b+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 1 ≤ (b+1)^3 := Nat.one_le_pow _ _ (by omega)
  exact ⟨(Nat.pow_le_pow_left (Nat.le_succ _) _).trans (slot_budget size (by omega)),
    slot_budget size (by omega)⟩

theorem menu_small (ok : Adequate d) : (menu d).Small b := by
  have h := menu_numbers (ok.nf.length_le_card.trans ok.small)
    (ok.nd.length_le_card.trans ok.dimsBound)
  constructor
  · change (sends d).length ≤ _
    rw [sends,values,functions_length,functions_length,List.length_finRange]
    exact h.1
  · change (replies d).length ≤ _
    rw [replies,functions_length,List.length_finRange,coefficients_length]
    exact h.2

variable [DecidableEq J]

def generate (s : Schedule n k b) (data : Data (Fin n) K J D b)
    (src : List (Op (Fin n))) : Wire (Fin n) :=
  synth s (menu data) (indices data) src

theorem generate_safe {s : Schedule n k b} {data : Data (Fin n) K J D b}
    (valid : s.Valid) (ok : Adequate data) (src : List (Op (Fin n))) :
    Safe k (source src).eval (generate s data src).net :=
  synth_safe valid (menu_sound ok) (indices_all ok) _

#print axioms schedules_exist
#print axioms menu_small
#print axioms menu_sound
#print axioms generate_safe
end Public
end Hazard.Build
