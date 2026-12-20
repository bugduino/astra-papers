import CubeMoment
import ZigPort

namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P Q V : Type} [Fintype I] [Fintype P] [Fintype Q] [Fintype V]
variable [Nonempty P] [Nonempty Q]

def split (P : Type) (n : ℕ) : (Fin (n+1) → P) ≃ ((Fin n → P) × P) where
  toFun x := (fun i => x i.succ,x 0)
  invFun x := Fin.cases x.2 x.1
  left_inv := by intro x; funext j; cases j using Fin.cases <;> simp
  right_inv := by intro x; simp

def relabel (G : Net I P) (e : V ≃ I) : Net V P :=
  let v := Equiv.prodCongr e (Equiv.refl P)
  v.trans (G.trans v.symm)

omit [Nonempty P] in
lemma Gap.relabel' {G : Net I P} {r : ℝ} (a : Gap G r) (e : V ≃ I) :
    Gap (relabel G e) r := by
  intro f hf
  let g := fun i => f (e.symm i)
  have he := a g ((change e.symm f).trans hf)
  have hh : energy g = energy f := change e.symm (fun i => (f i)^2)
  rw [hh] at he
  exact le_trans (le_of_eq (change e (fun x => (step G g x)^2))) he

def loops (I P : Type) : Net I P := Equiv.refl _
lemma stationary (f : I → ℝ) : step (loops I P) f = f := by
  funext i; exact const (I:=P) (f i)

lemma start [Unique I] (r : ℝ) : Gap (loops I P) r := by
  intro f hf
  rw [stationary]
  have h : f = fun _ => 0 := by
    funext i
    have e : f = fun _ => f i := funext fun j => congrArg f (Subsingleton.elim _ _)
    rwa [e,const] at hf
  rw [h]; simp [energy,av]

def tower (H : Net P Q) (e : P ≃ ((Q × Q) × (Q × Q))) :
    (i : ℕ) → Net (Fin i → P) (Q × Q)
  | 0 => loops _ _
  | i+1 => relabel (zigStep (tower H e i) H e) (split _ i)

lemma towers {H : Net P Q} (b : Gap H (1/100)) (e : P ≃ ((Q × Q) × (Q × Q))) (i : ℕ) :
    Gap (tower H e i) (1/4) := by
  induction i with
  | zero => rw [tower]; exact start _
  | succ i ih => rw [tower]; exact (zig_step ih b e).relabel' _

def walks (G : Net I P) : (n : ℕ) → Net I (Fin n → P)
  | 0 => loops _ _
  | n+1 => rename (chain (walks G n) G) (split _ n)

lemma steps (G : Net I P) (f : I → ℝ) (n : ℕ) :
    step (walks G (n+1)) f = step (walks G n) (step G f) := by
  rw [walks,← through]
  funext i
  exact change (split P n) (fun p => f (chain (walks G n) G (i,p)).1)

lemma powers {G : Net I P} {r : ℝ} (hr : Gap G r) (n : ℕ) :
    Gap (walks G n) (r^n) := by
  induction n with
  | zero => intro f _; simp only [walks,stationary,pow_zero,one_pow,one_mul,le_refl]
  | succ n ih => rw [walks,pow_succ]; exact (ih.chain' hr).rename' _

abbrev Port := Fin (2^21)
abbrev Node (i : ℕ) := Fin i → Cube 84
abbrev LongPort := Fin 40 → Port × Port

lemma seed : ∃ v : Port → Cube 84, ∀ u, u ≠ 0 → |bias v u| ≤ 1/100 :=
  shifts (by decide : 20000*(84+1) < 2^21)
def smallWalk := shift seed.choose
def frame : Cube 84 ≃ ((Port × Port) × (Port × Port)) :=
  Fintype.equivOfCardEq (by rw [cube_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]; decide)
def base (i : ℕ) : Net (Node i) (Port × Port) := tower smallWalk frame i
def long (i : ℕ) : Net (Node i) LongPort := walks (base i) 40
lemma node_card (i : ℕ) : Fintype.card (Node i) = 2^(84*i) := by
  rw [Fintype.card_fun,cube_card,Fintype.card_fin,pow_mul]
lemma long_card : Fintype.card LongPort = 2^1680 := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [← pow_add,← pow_mul]
theorem long_gap (i : ℕ) : Gap (long i) (1/2^80) := by
  have he : Gap (base i) (1/4) := towers (shift_gap _ seed.choose_spec) frame i
  rw [show (1/2^80:ℝ) = (1/4)^40 by norm_num]
  exact powers he _
#print axioms long_gap
end
end Astra.Walk
