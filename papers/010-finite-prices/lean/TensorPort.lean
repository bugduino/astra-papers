import WalkPowers
namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P : Type} [Fintype I] [Fintype P] [Nonempty I] [Nonempty P]
    {G : Net I P} {r : ℝ}

def horizontal (G : Net I P) : Net (I × I) P :=
  relabel (lift I G) (Equiv.prodComm _ _)
def tensor (G : Net I P) : Net (I × I) (P × P) :=
  chain (horizontal G) (lift I G)

lemma vertical (g : Gap G r) (f : I × I → ℝ) :
    energy (step (lift I G) f) ≤ r^2*(energy f - energy (mean f)) + energy (mean f) := by
  rw [energy_prod,energy_prod f]
  unfold mean
  conv_rhs => enter [1,2,2]; unfold energy
  conv_rhs => enter [2]; unfold energy
  rw [← sub,← scale,← add]
  apply avg_mono
  intro i
  let a := fun j => f (i,j)
  have he := g (fun j => a j-av a) (by rw [sub,const,sub_self])
  have eq : step G (fun j => a j - av a) = fun j => step G a j-av (step G a) := by
    rw [same]; funext j; simp only [step,sub,const]
  rw [eq,center,same,center] at he
  change energy (step G a) ≤ r^2*(energy a-(av a)^2)+(av a)^2
  linarith

lemma flip_mean (G : Net I P) (f : I × I → ℝ) :
    mean (step (horizontal G) f) = step G (mean f) := by
  funext i
  exact swap (fun j p => f ((G (i,p)).1,j))

lemma exact_parts (f : I × I → ℝ) :
    energy f = energy (fun x => f x - mean f x.1) + energy (mean f) := by
  rw [energy_prod,energy_prod (fun x => f x - mean f x.1)]
  unfold mean
  simp only [center]
  rw [sub]
  unfold energy; ring

lemma horizontal_remainder (G : Net I P) (f : I × I → ℝ) :
    energy (step (horizontal G) f) - energy (mean (step (horizontal G) f)) ≤
      energy f - energy (mean f) := by
  rw [exact_parts (step (horizontal G) f),exact_parts f,add_sub_cancel_right,
    add_sub_cancel_right,flip_mean]
  have eq : step (horizontal G) (fun x => f x - mean f x.1) =
      fun x => step (horizontal G) f x - step G (mean f) x.1 := by
    funext x
    unfold step
    rw [sub]; rfl
  rw [← eq]
  exact calm _ _

lemma commute (G : Net I P) (f : I × I → ℝ) :
    step (horizontal G) (step (lift I G) f) = step (lift I G) (step (horizontal G) f) := by
  funext x
  exact swap (fun p q => f ((G (x.1,p)).1,(G (x.2,q)).1))

theorem tensor_gap (g : Gap G r) : Gap (tensor G) r := by
  intro f hf
  have he := g (mean f) ((prod f).symm.trans hf)
  rw [tensor,through,commute]
  refine (vertical g _).trans ?_
  have hi := mul_le_mul_of_nonneg_left (horizontal_remainder G f) (sq_nonneg r)
  rw [← flip_mean G f] at he
  linarith
#print axioms tensor_gap
end
end Astra.Walk
