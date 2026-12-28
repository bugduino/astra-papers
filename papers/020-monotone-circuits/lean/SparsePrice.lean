import SparseShare
/-! Transferring the reference coding bound to the genuine common-set
law by a log test. -/
noncomputable section
namespace Sparse
open Finset
open Real (exp log)
variable {V Ω : Type*} [Fintype V] [DecidableEq V]
  {p t θ b L a d : ℝ} {μ : Law (Finset V)} {r u : ℕ}

theorem Law.jensen_exp (P : Law Ω) (F : Ω → ℝ) :
    exp (P.E F) ≤ P.E (fun i => exp (F i)) := by
  have hh := P.mono fun i => exp_support (P.E F) (F i)
  simp_rw [mul_comm (_-_) (exp _)] at hh
  rwa [P.add,P.const,P.mul,P.sub,P.const,sub_self,mul_zero,add_zero] at hh

theorem Law.mono_mass [Fintype Ω] (P : Law Ω) {F G : Ω → ℝ}
    (h : ∀ i, 0 < P.mass i → F i ≤ G i) : P.E F ≤ P.E G := by
  rw [P.expand,P.expand]
  refine sum_le_sum fun i _ => ?_
  rcases (P.mass_nn i).eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

theorem Law.pos_push [Fintype Ω] {α : Type*} (P : Law Ω) {x : Ω}
    (h : 0 < P.mass x) (F : Ω → α) : 0 < (P.map F).mass (F x) := by
  classical
  rw [P.map_mass]
  have hn (i) (_ : i ∈ univ) : 0 ≤ if F i = F x then P.mass i else 0 := by
    split; exact P.mass_nn _; exact le_rfl
  have hh := single_le_sum hn (mem_univ x)
  rw [if_pos rfl] at hh
  exact h.trans_le hh

namespace Tilt
variable (A : Tilt p μ)

theorem obs_price (ht : 0 < t) (ht1 : t < 1) (F : Finset V → ℝ)
    (h : (∑ K, Frag.ber (p*t) K * exp (F K)) ≤ 1) : A.avg t F ≤ A.cost := by
  have hh := A.dual_obs ht ht1 (fun _ K => F K)
  simp only [← sum_mul,Frag.ber_sum,one_mul] at hh
  exact hh.trans (by linarith)

theorem array_price (ht : 0 < t) (ht1 : t < 1) {s : ℝ} (R : Repetitions V r s θ) (he : s=p*t)
    (F : ArrayOn V r → ℝ) (h : (∑ x, iid (Frag.ber (p*t*θ)) x * exp (F x)) ≤ 1) :
    A.avg t (fun K => (R.kernel K).E F) ≤ A.cost := by
  subst s
  apply A.obs_price ht ht1
  have hp := rate_prod A.hp A.hp1 ht ht1
  rw [← R.mix (fun x => exp (F x))] at h
  exact le_trans (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left
    ((R.kernel K).jensen_exp F) (ber_pos hp.1 hp.2 K).le) h

def penaltyCost (V : Type*) [Fintype V] (b d L a : ℝ) (r u : ℕ) :=
  Fintype.card V * exp (-b) +
    ((smallSets V u).card:ℝ)*(exp a * (d+exp (-L)))^r

def receipt (θ b L a : ℝ) (u : ℕ) (x : ArrayOn V r) :=
  log (decoder b (A.weight θ) (A.partition θ L a u) x) -
    log (iid (Frag.ber (p*θ)) x)

theorem total_price (hθ : 0 < θ) (hθ' : θ < 1) (R : Repetitions V r (p/2) (2*θ))
    (hL : 0 ≤ L) (hd : Avoids μ d u) (hd' : 0 ≤ d) (a b : ℝ) :
    A.avg (1/2) (fun K => (R.kernel K).E (A.receipt θ b L a u)) ≤
      A.cost + penaltyCost V b d L a r u := by
  let Z := A.partition θ L a u (r := r)
  let m := A.weight θ
  let D := decoder b m Z
  let Δ := penaltyCost V b d L a r u
  have he : (∑ x, D x) ≤ exp Δ := by
    unfold D Δ penaltyCost
    rw [decoder_total,Real.exp_add,Real.exp_nat_mul]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
      (A.partition_bound r hθ hθ' hL hd hd' a) ?_ (by positivity)
    exact sum_nonneg fun x _ => mul_nonneg
      (prod_nonneg fun _ _ => A.weight_nn hθ hθ' _) (A.partition_pos _ _ _ _ _).le
  have hh : (∑ x, iid (Frag.ber (p*(1/2)*(2*θ))) x *
       exp (A.receipt θ b L a u (r:=r) x - Δ)) ≤ 1 := by
    rw [show p*(1/2)*(2*θ) = p*θ by ring]
    have hpt := rate_prod A.hp A.hp1 hθ hθ'
    have hpos (x : ArrayOn V r) : 0 < iid (Frag.ber (p*θ)) x :=
      prod_pos fun _ _ => ber_pos hpt.1 hpt.2 _
    have hdpos (x : ArrayOn V r) : 0 < D x :=
      decoder_pos b (A.weight_nn hθ hθ') (A.weight_sum hθ hθ') (A.partition_pos _ _ _ _) _
    calc
      _ = exp (-Δ) * ∑ x, D x := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        change _ * exp (log (D x) - log (iid (Frag.ber (p*θ)) x) - Δ) = _
        rw [sub_eq_add_neg _ Δ,Real.exp_add,Real.exp_sub,Real.exp_log (hdpos _),
          Real.exp_log (hpos _)]
        field_simp [(hpos x).ne']
        ring
      _ ≤ exp (-Δ) * exp Δ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have h := A.array_price half_pos half_lt
    R (by ring)
    (fun x => A.receipt θ b L a u x - Δ) hh
  simp only [Law.sub,Law.const] at h
  rw [A.avg_eq half_pos half_lt] at h ⊢
  simp only [mul_sub,sum_sub_distrib,← sum_mul,A.weight_sum half_pos half_lt] at h
  linarith

end Tilt
end Sparse
