import SparseSplice
/-! The shared-bit experiment under a fixed K. Each accepted residual
contributes a score in the exponential sum over matchings. -/
noncomputable section
namespace Sparse
open Finset
open Real (log exp)
variable {V : Type*} [Fintype V] [DecidableEq V] {p t L a : ℝ} {r : ℕ}

abbrev Trial (V : Type*) (r : ℕ) := Finset V × ArrayOn V r
def changed (T : Finset V) (z : Trial V r) := share T z.2 z.1

namespace Repetitions
variable (R : Repetitions V r p t)

def trial (ht : 0 < t) (ht1 : t < 1) (K : Finset V) : Law (Trial V r) :=
  (product V ht ht1).bind fun w => (R.kernel K).map fun x => (w,x)

theorem trial_old (ht : 0 < t) (ht1 : t < 1) (K : Finset V) (F : ArrayOn V r → ℝ) :
    (R.trial ht ht1 K).E (fun z => F z.2) = (R.kernel K).E F :=
  (product V ht ht1).const ((R.kernel K).E F)

theorem trial_new (ht : 0 < t) (ht1 : t < 1) (K T : Finset V) (hT : T ⊆ K)
    (i : Fin r) (F : Finset V → ℝ) :
    (R.trial ht ht1 K).E (fun z => F (changed T z i)) = thin t K F := by
  refine Eq.trans ?_ (splice_mean t T K hT F)
  change (∑ w, Frag.ber t w * (R.kernel K).E (fun x => F (splice T (x i) w))) = _
  exact sum_congr rfl fun w _ => by rw [R.single K i (fun x => F (splice T x w))]

theorem trial_forced (ht : 0 < t) (ht1 : t < 1) (K T H : Finset V) (hT : T ⊆ K) (hh : H ⊆ T)
    (i : Fin r) (F : Finset V → ℝ) :
    (R.trial ht ht1 K).E (fun z => if H ⊆ z.1 then F (changed T z i) else 0) =
      t^H.card * thin t K (fun x => F (x ∪ H)) := by
  refine Eq.trans ?_ (forced_mean ht T K H hT hh F)
  change (∑ w, Frag.ber t w * (R.kernel K).E (fun x => if H ⊆ w then F (splice T (x i) w) else 0)) = _
  refine sum_congr rfl fun w _ => ?_
  by_cases h : H ⊆ w
  · simp only [if_pos h]
    rw [R.single K i (fun x => F (splice T x w))]
  · simp only [if_neg h,Law.const]

end Repetitions

namespace Tilt.Pack
variable {V : Type*} [Fintype V] [LinearOrder V] {μ : Law (Finset V)} {A : Tilt p μ}
  {K : Finset V} {u Q : ℕ} {θ l σ τ : ℝ} (D : A.Pack θ l σ τ u Q K)

def cut (v : V) := D.core v ∩ D.T

def reward (L a : ℝ) (v : V) (i : Fin r) (z : Trial V r) :=
  if D.cut v ⊆ z.1 then a - L*A.b θ (D.edge v) (changed D.T z i) else 0

theorem score_lower (L a : ℝ) (z : Trial V r) :
    (∑ v ∈ D.J, ∑ i, D.reward L a v i z) ≤
      log (A.partition θ L a u (changed D.T z)) := by
  let I := D.J.filter (fun v => D.cut v ⊆ z.1)
  have hs : I ⊆ D.J := filter_subset _ _
  refine le_trans ?_ (A.score_le θ L a _ _ (D.matching I hs))
  have hinj : Set.InjOn D.edge ↑I := D.inj.mono hs
  have he (v : V) : (∑ i, D.reward L a v i z) =
      if D.cut v ⊆ z.1 then ∑ i, (a - L*A.b θ (D.edge v) (changed D.T z i)) else 0 := by
    by_cases h : D.cut v ⊆ z.1 <;> simp [reward,h]
  simp_rw [he]
  rw [← sum_filter]
  change (∑ v ∈ I, ∑ i, (a - L*A.b θ (D.edge v) (changed D.T z i))) ≤ _
  unfold Tilt.score tested
  simp_rw [sum_image hinj]
  rw [card_image_of_injOn hinj,sum_comm]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,neg_mul,sum_neg_distrib]
  exact le_of_eq (by ring)

theorem edge_le (h : Rates θ l σ τ) (v : V) (hv : v ∈ D.J) (x : Finset V) :
    A.b θ (D.edge v) (x ∪ D.cut v) ≤ A.b θ {v} (x ∪ D.core v) := by
  have hvT : v ∉ D.T := fun hT => D.outside v hv (D.sub hT)
  have he : x ∪ D.cut v ∪ D.edge v = x ∪ (D.core v ∪ {v}) := by
    ext i
    by_cases hi : i = v
    · simp [edge,cut,hi,hvT]
    · simp [edge,cut,hi]; tauto
  have hg := A.g_anti h.θpos h.θlt
    (union_subset_union (Subset.refl x) (inter_subset_left : D.cut v ⊆ D.core v))
  unfold b ratio
  rw [he,union_assoc]
  rcases (A.g_nn h.θpos h.θlt (x ∪ D.core v)).eq_or_lt with hz | hp
  · have hh : A.g θ (x ∪ (D.core v ∪ {v})) = 0 := by
      exact le_antisymm ((A.g_anti h.θpos h.θlt
        (union_subset_union (Subset.refl _) subset_union_left)).trans hz.ge)
        (A.g_nn h.θpos h.θlt _)
    rw [hh,zero_div,zero_div]
  exact div_le_div_of_nonneg_left (A.g_nn h.θpos h.θlt _) hp hg

theorem reward_mean (h : Rates θ l σ τ) (R : Repetitions V r (p/2) (2*θ))
    (hL : 0 ≤ L) (ha : 0 ≤ a - 2*σ*L) (v) (hv : v ∈ D.J) (i : Fin r) :
    (2*θ)^u * (a - 2*σ*L) ≤
      (R.trial h.θ₂pos h.θ₂lt K).E (D.reward L a v i) := by
  let F (x) := a - L*A.b θ (D.edge v) x
  have hh := R.trial_forced h.θ₂pos h.θ₂lt K D.T (D.cut v) D.sub inter_subset_right i F
  refine le_trans ?_ hh.ge
  apply mul_le_mul _ _ ha (pow_nonneg h.θ₂pos.le _)
  · exact pow_le_pow_of_le_one h.θ₂pos.le h.θ₂lt.le
      ((card_le_card inter_subset_left).trans (D.short v hv).le)
  · have he := (thin_mono h.θ₂pos h.θ₂lt K
      (fun x _ => D.edge_le h v hv x)).trans (D.score v hv)
    change a - 2*σ*L ≤ thin (2*θ) K (fun x => a-L*A.b θ (D.edge v) (x ∪ D.cut v))
    unfold thin at he ⊢
    simp only [mul_sub,sum_sub_distrib,← sum_mul,Frag.ber_sum,one_mul,mul_left_comm _ L,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left he hL]

theorem score_mean (h : Rates θ l σ τ) (R : Repetitions V r (p/2) (2*θ))
    (hL : 0 ≤ L) (ha : 0 ≤ a - 2*σ*L) :
    D.J.card * (r:ℝ) * (2*θ)^u * (a - 2*σ*L) ≤
    (R.trial h.θ₂pos h.θ₂lt K).E
      (fun z => log (A.partition θ L a u (changed D.T z))) := by
  refine le_trans ?_ ((R.trial _ _ _).mono (D.score_lower L a))
  simp only [Law.sum]
  have hh := sum_le_sum (s:=D.J) (fun v hv =>
    sum_le_sum (s:=univ) (fun i _ => D.reward_mean h R hL ha v hv i))
  refine le_trans ?_ hh
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Tilt.Pack
end Sparse
