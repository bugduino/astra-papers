import Reading536
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A W : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype W] {r t s K : ℕ} {I : Finset R} {ε : ℝ}
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {C : HalfCode R A r}

theorem subtract_projection {p q t x : ℝ} (h : (1-p)*q*t ≤ q*t+x-2*x) :
    x ≤ p*q*t := by linarith

theorem Reads.product_family (H : Reads C I s K ε)
    (ht : I.card+t=r) (he : 0 ≤ ε) (u : ∀ i, B i → A → ℂ)
    (hu : ∀ i, Ortho (u i)) (c : (∀ i, B i) → ℂ)
    (x : W → ArrayOn ↥Iᶜ A) (hx : ∀ i, x i ∈ closure (individual ↥Iᶜ A s))
    (size : Fintype.card W ≤ K) (l : W → ℂ) :
    (1-(∏ i, (Fintype.card (B i) : ℝ))*ε) * (Fintype.card A : ℝ)^t * mass (mix (frame u) c) ≤
      mass (C.contract I (mix (frame u) c) - mix x l) := by
  have E := H.simultaneous ht he (fun (v : ∀ i, B i) i => u i (v i)) (frame_ortho hu) c x hx size l
  simp only [Fintype.card_pi,Nat.cast_prod] at E
  exact E

theorem Reads.projected (H : Reads C I s K ε)
    (ht : I.card+t=r) (he : 0 ≤ ε) (u : ∀ i, B i → A → ℂ)
    (hu : ∀ i, Ortho (u i)) (c : (∀ i, B i) → ℂ)
    (x : W → ArrayOn ↥Iᶜ A) (hx : ∀ i, x i ∈ closure (individual ↥Iᶜ A s))
    (size : Fintype.card W ≤ K) (l : W → ℂ)
    (orth : cross (C.contract I (mix (frame u) c) - mix x l) (mix x l) = 0) :
    mass (mix x l) ≤ (∏ i, (Fintype.card (B i) : ℝ))*ε *
      (Fintype.card A : ℝ)^t * mass (mix (frame u) c) := by
  have E := H.product_family ht he u hu c x hx size l
  have T : cross (C.contract I (mix (frame u) c)) (mix x l) = (mass (mix x l) : ℂ) := by
    rw [← cross_self,← sub_eq_zero]
    simpa only [cross,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib] using orth
  rw [mass_sub,T,Complex.ofReal_re,C.contract_mass (by omega),show r-I.card=t by omega] at E
  exact subtract_projection E
end Candidate
