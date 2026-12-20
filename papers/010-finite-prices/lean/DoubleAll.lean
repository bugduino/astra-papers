import DoubleLaw
namespace Astra.Finite.Packed
noncomputable section
set_option synthInstance.maxSize 4096
open Classical Finset
variable {i o l B C : ℕ}

theorem sufficient (hi : Fits C l i) (ho : Fixed.factor l * Fixed.dist o ≤ l)
    (hc : Cert.multiplier 256 ≤ (2:ℤ)^C) :
    Nonempty (Setup i) ∧ ∀ cfg : Setup i,
      Nonempty (∀ x, Pairing cfg l o x) ∧ ∀ coupling : ∀ x, Pairing cfg l o x,
        ∀ B ≥ 5*l+1, Statement i o l B (testPrice coupling B) := by
  refine ⟨available hi.1,fun cfg => ⟨?_,fun coupling _ len => combined coupling hi ho len⟩⟩
  exact ⟨fun x => Classical.choice (cfg.pairing hc hi ho x)⟩

theorem encoded {u z : ℝ} (hu : u < Bank.alpha) (hz : z < beta)
    (hc : Cert.multiplier 256 ≤ (2:ℤ)^C) :
    ∃ l₀, ∀ l ≥ l₀, let i := index C l; let o := Fixed.index l
      Fits C l i ∧ Fixed.factor l * Fixed.dist o ≤ l ∧
      l < Fixed.factor l * (2^84*Fixed.dist o) ∧
      ((5*l+1:ℕ):ℝ)^u ≤ ((Bank.n i * Bank.r i : ℕ):ℝ) ∧
      ((5*l+1:ℕ):ℝ)^z ≤ ((Bank.n i^3:ℕ):ℝ) ∧
      Nonempty (Setup i) ∧ ∀ cfg : Setup i,
        Nonempty (∀ x, Pairing cfg l o x) ∧ ∀ coupling : ∀ x, Pairing cfg l o x,
          ∀ B ≥ 5*l+1, Statement i o l B (testPrice coupling B) := by
  obtain ⟨a,ha⟩ := choose C hu hz
  obtain ⟨b,hb⟩ := Fixed.eventual
  refine ⟨max a b,fun l hl => ?_⟩
  obtain ⟨hh,hu',hz'⟩ := ha l (le_trans (le_max_left _ _) hl)
  obtain ⟨ho,ho'⟩ := Fixed.index_spec (hb l (le_trans (le_max_right _ _) hl))
  exact ⟨hh,ho,ho',hu',hz',sufficient hh ho hc⟩

#print axioms encoded
end
end Astra.Finite.Packed
