import TensorPort
import Mathlib.Data.Nat.Log
namespace Astra.Walk
noncomputable section
open Classical Finset

abbrev Key := Fin (2^23)
abbrev Keys := Key × Key
abbrev State := Cube 184
abbrev Move := Fin 40 → Keys
abbrev Twice := Keys × Keys

lemma start_key : ∃ v : Key → State, ∀ u, u ≠ 0 → |bias v u| ≤ 1/100 :=
  shifts (by decide : 20000*(184+1) < 2^23)
def tiny := shift start_key.choose
def gearbox : State ≃ (Twice × Twice) :=
  Fintype.equivOfCardEq (by
    simp only [State,Twice,Keys,Key,cube_card,Fintype.card_prod,Fintype.card_fin]
    decide)

def parts (a b : ℕ) : Cube (a+b) ≃ Cube a × Cube b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def bits : ℕ → ℕ
  | 0 => 0
  | n+1 => (bits n + bits n) + 184

def halve (n : ℕ) : Cube (bits (n+1)) ≃ ((Cube (bits n) × Cube (bits n)) × State) :=
  (parts _ _).trans (Equiv.prodCongr (parts _ _) (Equiv.refl _))

def fast : (n : ℕ) → Net (Cube (bits n)) Keys
  | 0 => loops _ _
  | n+1 =>
    let g := chain (fast n) (fast n)
    relabel (zig (rename (tensor g) gearbox) tiny) (halve n)

theorem fast_gap (n : ℕ) : Gap (fast n) (1/4) := by
  induction n with
  | zero =>
    rw [fast,bits]
    exact start _
  | succ n ih =>
    rw [fast]
    exact (zig_gap ((tensor_gap (square_gap ih)).rename' gearbox)
      (shift_gap _ start_key.choose_spec)).relabel' _

def lev (m : ℕ) := Nat.log 2 (m+1)+1
lemma width (m : ℕ) : m ≤ bits (lev m) ∧ bits (lev m) ≤ 368*(m+1) ∧
    4^(lev m) ≤ 4*(m+1)^2 := by
  have he (n) : bits n + 184 = 184*2^n := by
    induction n with
    | zero => simp [bits]
    | succ n ih => rw [bits,pow_succ]; omega
  have ha : m+1 < 2^lev m := Nat.lt_pow_succ_log_self (by decide) _
  have hb : 2^lev m ≤ 2*(m+1) := by
    rw [lev,pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  refine ⟨by have := he (lev m); omega,by have := he (lev m); omega,?_⟩
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,mul_comm 2 (lev m),pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left hb _

def read (d l : ℕ) :
    Cube (bits (lev (d*l))) ≃ (Fin d → Cube l) × Cube (bits (lev (d*l))-d*l) :=
  let b := bits (lev (d*l))
  let p : Cube b ≃ Cube (d*l+(b-d*l)) :=
    Equiv.arrowCongr (finCongr (Nat.add_sub_of_le (width (d*l)).1).symm) (Equiv.refl _)
  let e : Cube (d*l) ≃ (Fin d → Cube l) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  p.trans ((parts _ _).trans (Equiv.prodCongr e (Equiv.refl _)))

def run (m : ℕ) : Net (Cube (bits (lev m))) Move := walks (fast (lev m)) 40
lemma run_gap (m : ℕ) : Gap (run m) (1/2^80) := by
  rw [show (1/2^80:ℝ) = (1/4)^40 by norm_num]
  exact powers (fast_gap _) _
lemma move_card : Fintype.card Move = 2^1840 := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add,← pow_mul]
#print axioms run_gap
end
end Astra.Walk
