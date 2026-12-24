import Fibers

/-! Half-rate codes as word sets. No linearity, interpolation, or index
conventions for the alphabet or rows are assumed. -/
noncomputable section
namespace Candidate
open Finset
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q]

def readRows (S : Finset R) (w : R → Q) : S → Q := fun i => w i

structure HalfCode (R Q : Type) [Fintype R] (r : ℕ) where
  size : Fintype.card R = 2*r
  words : Finset (R → Q)
  half : ∀ S : Finset R, S.card = r → Function.Bijective
    (fun w : ↥words => readRows S w.val)

namespace HalfCode
variable {r : ℕ} (C : HalfCode R Q r)

def read (S : Finset R) (w : ↥C.words) := readRows S w.val

theorem word_count : Fintype.card ↥C.words = Fintype.card Q ^ r := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset R)) (n := r) (by rw [card_univ,C.size]; omega)
  rw [Fintype.card_congr (Equiv.ofBijective _ (C.half S hs)), Fintype.card_fun,
    Fintype.card_coe, hs]

omit [DecidableEq R] [Fintype Q] in
theorem determines {S : Finset R} (hs : r ≤ S.card) : Function.Injective (C.read S) := by
  obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq hs
  intro w v hw
  apply (C.half U hc).1
  funext i
  exact congrFun hw ⟨i.val,hu i.property⟩

theorem two_blocks {I T : Finset R} (dis : Disjoint I T) (sz : I.card + T.card = r) :
    Function.Bijective (fun w : ↥C.words => (C.read I w, C.read T w)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro w v hw
    apply (C.half (I ∪ T) ((card_union_of_disjoint dis).trans sz)).1
    funext i
    rcases mem_union.mp i.property with h|h
    · exact congrFun (congrArg Prod.fst hw) ⟨i.val,h⟩
    · exact congrFun (congrArg Prod.snd hw) ⟨i.val,h⟩
  · rw [C.word_count, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, ← pow_add, sz]

include C in
omit [Fintype Q] in
theorem enough (I : Finset R) (hi : I.card ≤ r) : r ≤ Iᶜ.card := by
  rw [card_compl,C.size]
  omega

include C in
omit [Fintype Q] in
theorem extra_exists (I : Finset R) (hi : I.card ≤ r) :
    ∃ T : Finset R, Disjoint I T ∧ I.card + T.card = r := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show r - I.card ≤ Iᶜ.card by
    have := C.enough I hi
    omega)
  exact ⟨T,disjoint_left.mpr fun _ h h' => (mem_compl.mp (ht h')) h,by omega⟩

def cut {I T : Finset R} (dis : Disjoint I T) (sz : I.card + T.card = r) :
    Cut (I → Q) (T → Q) (↥Iᶜ → Q) :=
  Cut.ofProjections (C.read I) (C.read T) (C.read Iᶜ)
    (C.two_blocks dis sz) (C.determines (C.enough I (by omega)))

variable {I T : Finset R} (dis : Disjoint I T) (sz : I.card + T.card = r)

theorem encoding (w : ↥C.words) :
    (C.cut dis sz).encode (C.read I w,C.read T w) = C.read Iᶜ w :=
  Cut.ofProjections_eq _ _ _ _ _ _

variable [DecidableEq Q]
/-- Direct matrix product with the indicator of the original word set.
This definition sums over *words*, not over the chosen chart. -/
def contract (I : Finset R) (u : (I → Q) → ℂ) (y : (↥Iᶜ → Q)) : ℂ :=
  ∑ w : ↥C.words, if C.read Iᶜ w = y then u (C.read I w) else 0

include dis sz in
theorem contract_eq (u : (I → Q) → ℂ) : C.contract I u = (C.cut dis sz).up u := by
  let D := C.cut dis sz
  ext1 y
  by_cases h : ∃ p, D.encode p = y
  · obtain ⟨⟨a,t⟩,rfl⟩ := h
    obtain ⟨w, hw⟩ := (C.two_blocks dis sz).2 (a,t)
    have hwa : C.read I w = a := congrArg Prod.fst hw
    have hy : D.encode (a,t) = C.read Iᶜ w := by
      exact (congrArg D.encode hw.symm).trans (C.encoding dis sz w)
    have hinj := C.determines (C.enough I (by omega))
    change C.contract I u (D.encode (a,t)) = D.up u (D.encode (a,t))
    rw [Cut.up_on, hy]
    simp [contract, hinj.eq_iff, hwa]
  · have hn (w : ↥C.words) : C.read Iᶜ w ≠ y :=
      fun hw => h ⟨_,(C.encoding dis sz w).trans hw⟩
    rw [Cut.up_off _ _ h]
    simp [contract,hn]

theorem contract_mass (hi : I.card ≤ r) (u : (I → Q) → ℂ) :
    mass (C.contract I u) = (Fintype.card Q : ℝ)^(r - I.card) * mass u := by
  obtain ⟨U,hu,hsize⟩ := C.extra_exists I hi
  rw [C.contract_eq hu hsize, Cut.up_mass, Fintype.card_fun, Fintype.card_coe,
    Nat.cast_pow, show U.card = r - I.card by omega]

/- Every half of the moving letters has weighted marginal mass ‖u‖².
The full tensor has mass q^t ‖u‖², so each normalized marginal is q^(-t). -/
include dis sz in
theorem weighted_marginal (u : (I → Q) → ℂ) (a : T → Q) :
    (∑ w : ↥C.words, if C.read T w = a then ‖u (C.read I w)‖^2 else 0) = mass u := by
  let e := Equiv.ofBijective _ (C.two_blocks dis sz)
  let f := fun p : (I → Q) × (T → Q) => if p.2 = a then ‖u p.1‖^2 else 0
  change (∑ w, f (e w)) = mass u
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simp [f,mass]

end HalfCode
end Candidate
