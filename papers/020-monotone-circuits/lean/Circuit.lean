import Triangle
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! A topologically numbered DAG. Only operation gates count towards size.
Inputs may be used any number of times, as may a computed gate. -/
namespace Comparison

inductive Wire (E : Type) (s : ℕ) where
  | input (e : E)
  | const (r : ℝ)
  | gate (i : Fin s)

variable {E : Type} {s : ℕ}

def Wire.earlier (w : Wire E s) (i : Fin s) : Prop :=
  match w with
  | .gate j => j < i
  | _ => True

structure Circuit (E : Type) (s : ℕ) where
  left : Fin s → Wire E s
  right : Fin s → Wire E s
  ltL : ∀ i, (left i).earlier i
  ltR : ∀ i, (right i).earlier i
  op : Fin s → ℝ → ℝ → ℝ
  mono : ∀ i, Increasing (op i)
  out : Wire E s

def Wire.depthIndex (w : Wire E s) : ℕ :=
  match w with
  | .gate j => j.val+1
  | _ => 0

theorem Wire.depth_lt {w : Wire E s} {i : Fin s} (h : w.earlier i) :
    w.depthIndex < i.val + 1 := by
  cases w with
  | input => exact Nat.zero_lt_succ _
  | const => exact Nat.zero_lt_succ _
  | gate j => exact Nat.succ_lt_succ (show j.val < i.val from h)

namespace Circuit
variable (C : Circuit E s)

noncomputable def val (x : E → Bool) : Wire E s → ℝ
  | .input e => if x e then 1 else 0
  | .const r => r
  | .gate i => C.op i (val x (C.left i)) (val x (C.right i))
termination_by w => w.depthIndex
decreasing_by
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

@[simp] theorem val_input (x : E → Bool) (e : E) :
    C.val x (.input e) = if x e then 1 else 0 := by rw [val]
@[simp] theorem val_const (x : E → Bool) (r : ℝ) :
    C.val x (.const r) = r := by rw [val]
theorem val_gate (x : E → Bool) (i : Fin s) :
    C.val x (.gate i) = C.op i (C.val x (C.left i)) (C.val x (C.right i)) := by rw [val]

noncomputable def eval (x : E → Bool) : ℝ := C.val x C.out

theorem val_mono (x y : E → Bool) (h : ∀ e, x e = true → y e = true) (w : Wire E s) :
    C.val x w ≤ C.val y w := by
  cases w with
  | input e =>
    rw [val_input, val_input]
    split_ifs with a b <;> first | exact le_rfl | exact zero_le_one | exact (b (h e a)).elim
  | const => simp
  | gate i =>
    rw [val_gate,val_gate]
    exact C.mono i (val_mono x y h (C.left i)) (val_mono x y h (C.right i))
termination_by w.depthIndex
decreasing_by
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

end Circuit
end Comparison
