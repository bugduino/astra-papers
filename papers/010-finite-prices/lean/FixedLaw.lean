import FixedGraph
import FlagDepth
import Lengths
import IntegerPrices
namespace Astra.Finite.Fixed
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
noncomputable section
open Classical Finset Astra.Walk
variable {i B N : ℕ}

abbrev Output (i : ℕ) := Labels i × Fin 15
abbrev Word (i : ℕ) := Bits i ⊕ Output i
def instanceData (i : ℕ) := groupData (fixed i) (capacity i)
def M (i : ℕ) := 2^134 * dist i
def classes (i : ℕ) := 450*2^123*dist i
def d (i : ℕ) := 2^131*dist i
def r (i : ℕ) := dist i / 1024
def length (i : ℕ) := M i + classes i
lemma amount (i : ℕ) : Fintype.card (Output i) = classes i := by
  rw [Fintype.card_prod,number,Fintype.card_fin]; unfold classes; ring
lemma amount' (i : ℕ) : Fintype.card (Word i) = length i := by
  rw [Fintype.card_sum,whole,amount]; rfl
lemma step_bound (i : ℕ) : d i ≤ M i := by unfold d M; omega
lemma shift_bound (i : ℕ) : 10*r i ≤ M i := by unfold r M; omega
lemma ratio (i : ℕ) : 2^145*r i ≤ 2*M i ∧ length i ≤ 2^147*r i := by
  have hh : dist i = 1024*(2^(84*i)*2^14976) := by
    unfold dist units
    rw [show (14986:ℕ) = 10+14976 by decide,pow_add]
    ring
  unfold length M classes r
  omega

lemma spaced (i : ℕ) : Apart (nullspace (instanceData i).rows) (dist i) := by
  apply (repair i).apart (by decide)
  intro x hx j
  rw [← group_form]; exact hx j

lemma enough (i : ℕ) : dist i ≤ Fintype.card (Bits i) := by rw [whole]; omega
lemma occupancy (i : ℕ) : classes i + d i + r i ≤ Fintype.card (Bits i) := by
  rw [whole]; unfold classes d r; omega
lemma exp_bound (i : ℕ) : 2*Fintype.card (Bits i)*(r i+3*(10*r i)) ≤ d i*dist i := by
  rw [whole]
  have e := Nat.mul_le_mul_right (dist i) (Nat.div_mul_le_self (dist i) 1024)
  unfold r d
  ring_nf at e ⊢
  omega
lemma report_bound (i : ℕ) : Fintype.card (Output i → Bool) ≤ 2^classes i := by
  rw [report_size,amount]

abbrev Draws (i B : ℕ) := Sample (Bits i) (Labels i) (grid (depthCap (Word i) B)) (d i)
def prices (i B : ℕ) := point ((instanceData i).plan (depthCap (Word i) B) (d i))
  (T:=grid (depthCap (Word i) B)) (d:=d i)

theorem graph_depth (i B : ℕ) (size : length i ≤ B) :
    Nonempty (Draws i B) ∧ (∀ z : Draws i B, Integral (prices i B z)) ∧
    (∀ z : Draws i B, ∀ j, |prices i B z j| ≤
      (2:ℝ)^digits (length i) (d i) (depthCap (Word i) B)) ∧
    ∀ K, 1 ≤ K → K ≤ tolerance B →
    ∀ f : Fn (Word i), ∀ depth leaves, Rational (Word i) depth leaves f →
      (depth ≤ 10*r i ∨ leaves ≤ 2^r i) →
      Rate (fun z : Draws i B => Success (graph (instanceData i).report) f K (prices i B z))
        (4/2^r i) := by
  have big : M i ≤ B := le_trans (Nat.le_add_right _ _) size
  have bd : B ≤ depthCap (Word i) B := le_trans (Nat.le_add_right _ _)
    (Nat.le_mul_of_pos_right (B+2) (by omega))
  let a := instanceData i
  let s := a.plan (depthCap (Word i) B) (d i)
  refine ⟨seeds _ _ _ _,fun z => s.integral_point (Integral.lock Sum.inr id _) z,?_,?_⟩
  · intro z j
    have val := s.size_point a.bound (grid_pos _) Sum.inr_injective (bits:=id) rfl z j
    have sm : Fintype.card (Labels i) ≤ 2*Fintype.card (Word i) := by
      rw [number,amount']; unfold length M; omega
    have hb := width_bound (Word i) (Labels i) (d:=d i) (B:=depthCap (Word i) B) sm
      (H:=1) (by exact Nat.one_le_pow _ _ (by positivity))
    rw [amount'] at hb
    exact val.trans (by exact_mod_cast hb)
  intro K hk hK f depth leaves c sm
  have t := a.test (spaced i) (enough i) ((step_bound i).trans (big.trans bd))
  have kk := hK.trans (show tolerance B ≤ tolerance (depthCap (Word i) B) from
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) bd))
  have cost := (shift_bound i).trans big
  have result := t.shallow (by omega : r i ≤ depthCap (Word i) B)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right cost _))
    (exp_bound i) (report_bound i) (occupancy i) hk kk c sm
  exact result.reindex

#print axioms graph_depth
end
end Astra.Finite.Fixed
