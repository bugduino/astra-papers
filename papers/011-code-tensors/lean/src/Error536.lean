import Product536
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V W : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype V] [Fintype W] {r t s K : ℕ} {I : Finset R} {ε : ℝ}
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {C : HalfCode R A r}

theorem mix_twice {X : Type} (b : V → X → ℂ) (c : W → V → ℂ) (l : W → ℂ) :
    mix (fun w => mix b (c w)) l = mix b (mix c l) := by
  funext x
  simp only [mix,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [Fintype A] in
theorem contracted_mix (C : HalfCode R A r) (I : Finset R) (u : W → (I → A) → ℂ)
    (x : W → ArrayOn ↥Iᶜ A) (l : W → ℂ) :
    mix (fun w => C.contract I (u w) - x w) l = C.contract I (mix u l) - mix x l := by
  funext y
  simp only [mix,Pi.sub_apply,mul_sub,sum_sub_distrib]
  congr 1
  simp only [HalfCode.contract,mix,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  split <;> simp_all only [ite_true,ite_false,mul_zero,sum_const_zero]

theorem Reads.errors (H : Reads C I s K ε)
    (ht : I.card+t=r) (he : 0 ≤ ε) (u : ∀ i, B i → A → ℂ)
    (hu : ∀ i, Ortho (u i)) (v : W → I → A → ℂ)
    (hv : ∀ w i, ∃ c, v w i = mix (u i) c)
    (x : W → ArrayOn ↥Iᶜ A) (hx : ∀ i, x i ∈ closure (individual ↥Iᶜ A s))
    (size : Fintype.card W ≤ K) (l : W → ℂ) :
    (1-(∏ i, (Fintype.card (B i) : ℝ))*ε) * (Fintype.card A : ℝ)^t *
        mass (mix (fun w => pure (v w)) l) ≤
      mass (mix (fun w => C.contract I (pure (v w)) - x w) l) := by
  choose c hc using hv
  let f (w : W) (p : ∀ i, B i) := ∏ i, c w i (p i)
  have E : (fun w => pure (v w)) = fun w => mix (frame u) (f w) := by
    funext w
    rw [show v w = fun i => mix (u i) (c w i) from funext (hc w)]
    exact frame_expand u (c w)
  rw [contracted_mix C I (fun w => pure (v w)) x l,E,mix_twice]
  exact H.product_family ht he u hu (mix f l) x hx size l

end Candidate
