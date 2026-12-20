import PortMean

namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P Q V : Type} [Fintype I] [Fintype P] [Fintype Q] [Fintype V]
variable [Nonempty P] [Nonempty Q]

abbrev Net (I P : Type) := Equiv.Perm (I × P)
def step (G : Net I P) (f : I → ℝ) (i : I) := av fun p => f (G (i,p)).1
def Gap (G : Net I P) (r : ℝ) := ∀ f : I → ℝ, av f = 0 →
    energy (step G f) ≤ r^2 * energy f

lemma same (G : Net I P) (f : I → ℝ) : av (step G f) = av f := by
  let F : I × P → ℝ := fun x => f x.1
  have hh := change G F
  rw [prod,prod F] at hh
  simpa only [F,const] using hh

lemma calm (G : Net I P) (f : I → ℝ) : energy (step G f) ≤ energy f := by
  let F : I × P → ℝ := fun x => f x.1
  calc
    _ ≤ av (fun i => av (fun p => (F (G (i,p)))^2)) :=
      avg_mono fun i => contraction _
    _ = _ := by
      have hh := change G (fun x => (F x)^2)
      rw [prod,prod (fun x => (F x)^2)] at hh
      simpa only [F,const] using hh

def chain (G : Net I P) (H : Net I Q) : Net I (P × Q) where
  toFun x :=
    let y := G (x.1,x.2.1)
    let z := H (y.1,x.2.2)
    (z.1,y.2,z.2)
  invFun x :=
    let y := H.symm (x.1,x.2.2)
    let z := G.symm (y.1,x.2.1)
    (z.1,z.2,y.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

omit [Nonempty P] [Nonempty Q] in
lemma through (G : Net I P) (H : Net I Q) (f : I → ℝ) :
    step (chain G H) f = step G (step H f) := by
  funext i
  exact prod (fun x => f (chain G H (i,x)).1)

variable {r s : ℝ} {G : Net I P} {H : Net I Q}
omit [Nonempty P] in
lemma Gap.chain' (a : Gap G r) (b : Gap H s) : Gap (chain G H) (r*s) := by
  intro f hf
  rw [through,mul_pow,mul_assoc]
  exact (a _ ((same _ _).trans hf)).trans (mul_le_mul_of_nonneg_left (b _ hf) (sq_nonneg _))

omit [Nonempty P] [Nonempty Q] in
def rename (G : Net I P) (e : Q ≃ P) : Net I Q :=
  let v := Equiv.prodCongr (Equiv.refl I) e
  v.trans (G.trans v.symm)

omit [Nonempty P] [Nonempty Q] in
lemma Gap.rename' (a : Gap G r) (e : Q ≃ P) : Gap (rename G e) r := by
  intro f hf
  rw [show step (rename G e) f = step G f by funext i; exact change e (fun p => f (G (i,p)).1)]
  exact a _ hf

def lift (I : Type) (H : Net P Q) : Net (I × P) Q :=
  let a := Equiv.prodAssoc I P Q
  a.trans ((Equiv.prodCongr (Equiv.refl I) H).trans a.symm)

def mean (f : I × P → ℝ) (i : I) := av fun p => f (i,p)
def copy (P : Type) (f : I → ℝ) (x : I × P) := f x.1
def move (G : Net I P) (f : I × P → ℝ) (x : I × P) := f (G x)
lemma repeat_energy (f : I → ℝ) : energy (copy P f) = energy f := by
  rw [energy_prod]
  simp only [copy,energy,const]
omit [Nonempty P] in
lemma move_energy (G : Net I P) (f : I × P → ℝ) : energy (move G f) = energy f :=
  change G (fun x => (f x)^2)
omit [Nonempty P] in
lemma move_mean (G : Net I P) (f : I × P → ℝ) : av (move G f) = av f := change G f

lemma distortion (H : Net P Q) (b : Gap H s) (f : I × P → ℝ) :
    energy (fun x => step (lift I H) f x - copy P (mean f) x) ≤ s^2*energy f := by
  rw [energy_prod,energy_prod f,← scale]
  apply avg_mono
  intro i
  let a (p : P) := f (i,p)
  have he := b (fun p => a p-av a) (by rw [sub,const,sub_self])
  rw [center a] at he
  have eq : step H (fun p => a p-av a) = fun p => step H a p - av a := by
    funext p; simp only [step,sub,const]
  rw [eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))

end
end Astra.Walk
