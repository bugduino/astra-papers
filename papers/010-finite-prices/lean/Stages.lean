import WalkPowers
namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P : Type} [Fintype I] [Fintype P] [Nonempty P]

abbrev Path (I P : Type) (n : ℕ) := I × (Fin n → P)

def peel (I P : Type) (n : ℕ) : Path I P (n+1) ≃ ((I × P) × (Fin n → P)) :=
  ((Equiv.prodCongr (Equiv.refl I) ((split P n).trans (Equiv.prodComm _ _)))).trans
    (Equiv.prodAssoc _ _ _).symm

def one (G : Net I P) (n : ℕ) : Path I P (n+1) ≃ (Path I P n × P) :=
  (peel I P n).trans ((Equiv.prodCongr G (Equiv.refl _)).trans
    (((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl I)
      (Equiv.prodComm _ _))).trans (Equiv.prodAssoc _ _ _).symm))

def stage (G : Net I P) : (n : ℕ) → Fin (n+1) → Equiv.Perm (Path I P n)
  | 0,_ => Equiv.refl _
  | n+1,j => Fin.cases (Equiv.refl _) (fun k =>
    (one G n).trans ((Equiv.prodCongr (stage G n k) (Equiv.refl P)).trans
      ((Equiv.prodAssoc I (Fin n → P) P).trans (Equiv.prodCongr (Equiv.refl I) (split P n).symm)))) j

def site (G : Net I P) {n : ℕ} (j : Fin (n+1)) (x : Path I P n) := (stage G n j x).1
omit [Fintype I] [Fintype P] [Nonempty P] in
lemma site_zero (G : Net I P) {n : ℕ} (x : Path I P n) :
    site G 0 x = x.1 := by cases n <;> rfl
omit [Fintype I] [Fintype P] [Nonempty P] in
lemma site_succ (G : Net I P) {n : ℕ} (j : Fin (n+1)) (x : Path I P (n+1)) :
    site G j.succ x = site G j (one G n x).1 := rfl

def iter (G : Net I P) : ℕ → (I → ℝ) → I → ℝ
  | 0,f => f
  | k+1,f => step G (iter G k f)

lemma from_start (G : Net I P) (f : I → ℝ) (i : I) (n : ℕ) (j : Fin (n+1)) :
    av (fun p : Fin n → P => f (site G j (i,p))) = iter G j.val f i := by
  induction n generalizing i with
  | zero =>
    have : j = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
    subst j; simp only [site_zero,const,Fin.val_zero,iter]
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp only [site_zero,const,Fin.val_zero,iter]
    | succ j =>
      let e := (split P n).trans (Equiv.prodComm _ _)
      rw [← change e.symm (fun p => f (site G j.succ (i,p))),prod,Fin.val_succ,iter,step]
      apply congrArg av
      funext a
      have hh (p : Fin n → P) :
          (one G n (i,e.symm (a,p))).1 = ((G (i,a)).1,p) := by
        simp [one,peel,e]
      simp only [site_succ,hh,ih]

lemma joint (G : Net I P) (f g : I → ℝ) (n : ℕ) (i j : Fin (n+1)) (h : i < j) :
    av (fun x : Path I P n => f (site G i x)*g (site G j x)) =
      av (fun y => f y*iter G (j.val-i.val) g y) := by
  induction n with
  | zero => change i.val < j.val at h; omega
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [prod]
      simp only [site_zero,scale,Fin.val_zero,Nat.sub_zero,from_start]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ j =>
        let F (z : Path I P n × P) := f (site G i z.1)*g (site G j z.1)
        have eq := change (one G n) F
        rw [prod F] at eq
        simp only [F,const] at eq
        simp only [site_succ,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
        exact eq.trans (ih i j (Nat.lt_of_succ_lt_succ h))
end
end Astra.Walk
