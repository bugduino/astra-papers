import Translations
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Exact product expansion of the normalized code projector.
Only the number of rowwise substitutions is charged here. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical

private theorem chi_sum {V ι : Type} [AddCommGroup V] (χ : AddChar V ℂ)
    (s : Finset ι) (f : ι → V) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

variable {A T B : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup B]
variable [Fintype A] [Fintype T] [Fintype B]
namespace Cut
variable (C : Cut A T B) (h : C.Additive)

abbrev Phases := AddChar (B ⧸ (C.codeMap h).range) ℂ

theorem phase_card (sz : Fintype.card B = Fintype.card A * Fintype.card T ^ 2) :
    Fintype.card (C.Phases h) = Fintype.card T :=
  AddChar.card_eq.trans (C.index h sz)

theorem avg (sz : Fintype.card B = Fintype.card A * Fintype.card T ^ 2)
    (f : B → ℂ) (b : B) :
    C.project f b =
      (∑ χ : C.Phases h, ∑ t : T,
        χ (QuotientAddGroup.mk' (C.codeMap h).range b) * f (b + C.encode (0,t))) /
      (Fintype.card T : ℂ)^2 := by
  have hn : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [coset_average C h]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, C.index h sz]
  have hb : (QuotientAddGroup.mk' (C.codeMap h).range b = 0) ↔
      b ∈ (C.codeMap h).range := QuotientAddGroup.eq_zero_iff b
  by_cases hb' : b ∈ (C.codeMap h).range
  · rw [if_pos hb', if_pos (hb.mpr hb')]
    field_simp
    ring
  · rw [if_neg hb', if_neg (mt hb.mp hb'), zero_mul, zero_div]

end Cut

/-- Each component only permutes the input letters and scales the response
separately at each row. This is stronger than allowing arbitrary linear maps. -/
structure RowShift (R Q : Type) [AddCommGroup Q] where
  delta : R → Q
  scale : R → Q → ℂ

def RowShift.act {R Q : Type} [Fintype R] [AddCommGroup Q] (S : RowShift R Q)
    (f : (R → Q) → ℂ) (b : R → Q) : ℂ :=
  (∏ i, S.scale i (b i)) * f (b + S.delta)

namespace Cut
variable {R Q : Type} [Fintype R] [DecidableEq R] [AddCommGroup Q] [Fintype Q]
variable (C : Cut A T (R → Q)) (h : C.Additive)

def localMap (p : C.Phases h × T) : RowShift R Q where
  delta := C.encode (0,p.2)
  scale i a := p.1 (QuotientAddGroup.mk' (C.codeMap h).range (Pi.single i a))

omit [Fintype A] [Fintype T] [Fintype Q] in
theorem local_action (p : C.Phases h × T) (f : (R → Q) → ℂ) (b : R → Q) :
    (C.localMap h p).act f b =
     p.1 (QuotientAddGroup.mk' (C.codeMap h).range b) * f (b + C.encode (0,p.2)) := by
  simp only [RowShift.act, localMap]
  rw [← chi_sum, ← map_sum, Finset.univ_sum_single]

include h in
theorem expansion (sz : Fintype.card (R → Q) = Fintype.card A * Fintype.card T ^ 2) :
    ∃ S : Fin (Fintype.card T ^ 2) → RowShift R Q,
      ∀ f b, C.project f b = (∑ i, (S i).act f b) / (Fintype.card T : ℂ)^2 := by
  let e : Fin (Fintype.card T ^ 2) ≃ (C.Phases h × T) :=
    Fintype.equivOfCardEq (by
      have card := C.phase_card h sz
      exact (Fintype.card_fin _).trans ((pow_two _).trans
        ((congrArg (fun n => n * Fintype.card T) card.symm).trans
          (Fintype.card_prod _ _).symm)))
  refine ⟨fun i => C.localMap h (e i), ?_⟩
  intro f b
  rw [C.avg h sz, Equiv.sum_comp e (fun p => (C.localMap h p).act f b), Fintype.sum_prod_type]
  simp_rw [local_action]
end Cut

namespace HalfCode
variable {R Q : Type} [Fintype R] [DecidableEq R] [AddCommGroup Q] [Fintype Q]
variable {r : ℕ} (C : HalfCode R Q r) {I T : Finset R}

theorem product_count (dis : Disjoint I T) (sz : I.card + T.card = r)
    (hc : ∀ u ∈ C.words, ∀ v ∈ C.words, u + v ∈ C.words) :
    ∃ S : Fin (Fintype.card Q ^ (2 * (r-I.card))) → RowShift ↥Iᶜ Q,
      ∀ f b, (C.cut dis sz).project f b =
        (∑ i, (S i).act f b) / (Fintype.card Q : ℂ)^(2 * (r-I.card)) := by
  have E := Cut.expansion _ (C.cut_additive dis sz hc) (C.size_cut sz)
  have he : Fintype.card (T → Q) ^ 2 = Fintype.card Q ^ (2 * (r-I.card)) := by
    rw [Fintype.card_fun, Fintype.card_coe, ← pow_mul, show T.card * 2 = 2 * (r-I.card) by omega]
  have hc' : (Fintype.card (T → Q) : ℂ) ^ 2 = (Fintype.card Q : ℂ)^(2 * (r-I.card)) := by
    exact_mod_cast he
  rw [hc', he] at E
  exact E
end HalfCode
end Candidate
