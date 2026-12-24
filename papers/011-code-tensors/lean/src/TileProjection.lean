import PatternEnergy
import Mathlib.Tactic.Abel
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A : Type} [Fintype A]

def copies (u : A → ℂ) (k : ℕ) (x : Fin k → A) := ∏ i, u (x i)

theorem copies_cross (u v : A → ℂ) (k : ℕ) :
    cross (copies u k) (copies v k) = cross u v ^ k := by
  have E := Fintype.prod_sum (κ := fun _ : Fin k => A)
    (fun (_ : Fin k) a => conj (u a) * v a)
  rw [prod_const,card_univ,Fintype.card_fin] at E
  simpa only [cross,copies,map_prod,prod_mul_distrib] using E.symm

theorem copies_mass (u : A → ℂ) (k : ℕ) :
    mass (copies u k) = mass u ^ k := by
  apply Complex.ofReal_injective
  rw [← cross_self,copies_cross,cross_self,Complex.ofReal_pow]

def matched (u v : A → ℂ) := cross u v • u

theorem matched_mass (u v : A → ℂ) (hu : mass u = 1) :
    mass (matched u v) = ‖cross u v‖^2 := by rw [matched,mass_smul,hu,mul_one]

theorem match_rest (u v : A → ℂ) (hu : mass u = 1) :
    cross (matched u v) (v - matched u v) = 0 := by
  have E : cross u (v - matched u v) = cross u v - cross u v * cross u u := by
    conv_rhs => arg 2; arg 2; unfold cross
    unfold matched cross
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [matched,cross_smul]
  rw [cross_self,hu,Complex.ofReal_one,mul_one,sub_self] at E
  unfold matched at E
  rw [E,mul_zero]

theorem rest_mass (u v : A → ℂ) (hu : mass u = 1) (hv : mass v = 1) :
    mass (v - matched u v) = 1 - ‖cross u v‖^2 := by
  have H := mass_sub (matched u v) v
  rw [matched_mass u v hu,hv,matched,cross_smul,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re] at H
  rw [mass,show v - matched u v = -(matched u v - v) by abel]
  simp only [Pi.neg_apply,norm_neg]
  exact H.trans (by ring)
end Candidate.Box
