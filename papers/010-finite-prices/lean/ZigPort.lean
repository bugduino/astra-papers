import Ports
namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q] [Nonempty I] [Nonempty P] [Nonempty Q]
variable {G : Net I P} {H : Net P Q}

def via (G : Net I P) (H : Net P Q) : Net (I × P) Q :=
  (lift I H).trans (Equiv.prodCongr G (Equiv.refl Q))

def zig (G : Net I P) (H : Net P Q) : Net (I × P) (Q × Q) :=
  chain (via G H) (lift I H)

lemma combine (u v : I → ℝ) :
    energy u ≤ 2*energy v + 2*energy (fun x => u x - v x) := by
  simpa only [add_sub_cancel] using add_bound v (fun x => u x - v x)

set_option maxHeartbeats 180000 in
lemma middle (a : Gap G (1/16)) (b : Gap H (1/100))
    (f : I × P → ℝ) (hf : av f = 0) :
    energy (mean (move G (step (lift I H) f))) ≤
      2*((1/16:ℝ)^2*energy f) + 2*((1/100:ℝ)^2*energy f) := by
  let g := move G (step (lift I H) f)
  let t := move G (copy P (mean f))
  have ha : av (mean f) = 0 := (prod f).symm.trans hf
  have he : energy (mean t) ≤ (1/16:ℝ)^2*energy f :=
    (a (mean f) ha).trans (mul_le_mul_of_nonneg_left (reduce f) (sq_nonneg _))
  have hs : energy (fun x => g x - t x) ≤ (1/100:ℝ)^2*energy f := by
    change energy (move G (fun x => step (lift I H) f x - copy P (mean f) x)) ≤ _
    rw [move_energy]
    exact distortion H b f
  refine (combine (mean g) (mean t)).trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) ?_)
  have eq : (fun i => mean g i - mean t i) = mean (fun x => g x - t x) := by
    funext i; simp only [mean,sub]
  rw [eq]
  exact mul_le_mul_of_nonneg_left ((reduce (fun x => g x - t x)).trans hs) (by norm_num)

lemma zig_gap (a : Gap G (1/16)) (b : Gap H (1/100)) : Gap (zig G H) (1/4) := by
  intro f hf
  rw [zig,through]
  let g := move G (step (lift I H) f)
  have e := combine (step (lift I H) g) (copy P (mean g))
  rw [repeat_energy] at e
  have hg : energy g ≤ energy f := by
    unfold g
    rw [move_energy]
    exact calm _ _
  have low := middle a b f hf
  change energy (mean g) ≤ _ at low
  change energy (step (lift I H) g) ≤ _
  linarith only [e,hg,low,distortion H b g,nn f]

lemma square_gap {G : Net I P} (a : Gap G (1/4)) : Gap (chain G G) (1/16) := by
  rw [show (1/16:ℝ) = 1/4*(1/4) by norm_num]
  exact a.chain' a

def zigStep (G : Net I (Q × Q)) (H : Net P Q) (e : P ≃ ((Q × Q) × (Q × Q))) :
    Net (I × P) (Q × Q) := zig (rename (chain G G) e) H

theorem zig_step {G : Net I (Q × Q)} (a : Gap G (1/4)) (b : Gap H (1/100))
    (e : P ≃ ((Q × Q) × (Q × Q))) :
    Gap (zigStep G H e) (1/4) := zig_gap ((square_gap a).rename' e) b

#print axioms zig_step
end
end Astra.Walk
