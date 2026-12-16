import Hybrid

namespace Iso
open Finset
noncomputable section
variable {X C U T R S : Type} {m b : ℕ}
variable (yes no : X → U) (tag : D R) (coins : D S)
  (run : (Fin m → U) → (Fin m → R) → S → T)
  (score : T → X → R → ℝ)
  (cost : C → X → ℝ)

def total (p : D X) (k : ℕ) :=
  (tag.vec m).E fun r => coins.E fun s => (p.vec m).E fun x =>
    ∑ i, trial yes no run score i k x r s

theorem upper_total [Fintype T] (p : D X)
    (hb : Fintype.card T ≤ 2^b) {τ μ : ℝ} (ht : 0 ≤ τ) (hs : τ ≤ 1)
    (hf : ∀ t x r, |score t x r| ≤ 1) (hm : ∀ t x, tag.E (score t x) ≤ μ) :
    τ * total yes no tag coins run score p 0 ≤ b + (m:ℝ) * (τ*μ + τ^2) := by
  unfold total
  rw [D.swap, ← D.mul]
  apply coins.le
  intro s
  rw [D.swap, ← D.mul]
  apply (p.vec m).le
  intro x
  have he (i : Fin m) : line yes no x i 0 = fun j => yes (x j) := by
    funext j
    simp [line]
  simp only [trial,he]
  exact observed tag (fun t i => score t (x i)) (fun r => run (fun j => yes (x j)) r s)
    hb ht hs (fun t i => hf t (x i)) (fun t i => hm t (x i))

theorem lower_total (p : D X) (pay : R → ℝ) {v : ℝ} (hv : v ≤ tag.E pay)
    (finish : ∀ x r i, pay (r i) ≤ coins.E (trial yes no run score i m x r)) :
    m*v ≤ total yes no tag coins run score p m := by
  unfold total
  have h (r : Fin m → R) :
      ∑ i, pay (r i) ≤ coins.E (fun s => (p.vec m).E (fun x =>
          ∑ i, trial yes no run score i m x r s)) := by
    rw [D.swap]
    apply D.ge
    intro x
    rw [D.sum]
    exact sum_le_sum fun i _ => finish x r i
  apply le_trans _ ((tag.vec m).mono h)
  rw [D.sum]
  simp_rw [tag.coordinate _ pay]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

/-- Gap test for an arbitrary distribution on pairs of positive and
negative instances. There is no promise on intermediate lists. -/
theorem distinguish [Fintype T] (p : D X)
    (hb : Fintype.card T ≤ 2^b) {τ μ η v : ℝ}
    (ht : 0 < τ) (hs : τ ≤ 1) (hp : 0 < η)
    (hf : ∀ t x r, |score t x r| ≤ 1) (hm : ∀ t x, tag.E (score t x) ≤ μ)
    (pay : R → ℝ) (hv : v ≤ tag.E pay)
    (finish : ∀ x r i, pay (r i) ≤ coins.E (trial yes no run score i m x r))
    (localTest : LocalTests yes no run score cost)
    (gap : b + (m:ℝ)*(τ*μ + τ^2) + τ * (m*(m*(2*η))) < τ * (m*v)) :
    ∃ c, p.E (cost c) ≤ -2*η := by
  by_contra! h
  have hu := upper_total yes no tag coins run score p hb ht.le hs hf hm
  have hl := lower_total yes no tag coins run score p pay hv finish
  have hg : total yes no tag coins run score p m ≤
      total yes no tag coins run score p 0 + m*(m*(2*η)) := by
    unfold total
    have hc := charge yes no run score cost p hp.le (fun c => (h c).le) localTest
    have hh := (tag.vec m).mono (fun r => coins.mono (hc r))
    simp only [D.add, D.const] at hh
    exact hh
  have he := mul_le_mul_of_nonneg_left (hl.trans hg) ht.le
  rw [mul_add] at he
  exact (not_le_of_gt gap) (he.trans (add_le_add_right hu _))

end
end Iso
