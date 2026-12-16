import PairLoop

/-! Unary arithmetic on the binary cells. Only a length bounded by
the common exponential scale may be used as a loop count. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {f g : I → Cell} {a b : I → ℕ}

theorem Runs.blank (h : Runs t f) : Runs t (fun i => Cell.flag (decide (f i = nil))) := by
  obtain ⟨p,h,b⟩ := h
  refine ⟨.test p .empty (.cons .empty .empty),fun i => ?_,
    (b.plus (.const 4)).mono fun i => ?_⟩
  · simp only [run,h,Cell.flag,decide_eq_true_eq]; split <;> rfl
  · simp only [run]; split <;> simp only [run] <;> omega

theorem Runs.slide (h : Runs t f) (n : Runs t (fun i => num (a i))) (len : Fits t a) :
    Runs t (fun i => (Cell.right^[a i]) (f i)) := by
  refine Runs.repeat a (fun i k => (Cell.right^[k]) (f i)) n len h ?_
  intro J s x k _ _ u
  exact u.snd.cast (fun j => (Function.iterate_succ_apply' ..).symm)

theorem right_num (a b : ℕ) : (Cell.right^[b]) (num a) = num (a-b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,← Nat.sub_sub]
    cases a-b <;> simp [right]

structure Count (t : Task I) (a : I → ℕ) : Prop where
  read : Runs t (fun i => num (a i))
  bound : Fits t a

namespace Count

theorem pull {J : Type} {s : Task J} (h : Count t a) (x : Access s t) :
    Count s (fun j => a (x j)) := ⟨h.read.pull x,h.bound.pull x⟩

theorem const (n : ℕ) : Count t (fun _ => n) := ⟨.literal (num n),.const n⟩

theorem succ (h : Count t a) : Count t (fun i => a i + 1) :=
  ⟨(Runs.empty.both h.read).cast (fun _ => (num_succ _).symm), h.bound.plus (.const 1)⟩

theorem plus (h : Count t a) (k : Count t b) : Count t (fun i => a i + b i) := by
  refine ⟨Runs.repeat b (fun i j => num (a i+j)) k.read k.bound h.read ?_,h.bound.plus k.bound⟩
  intro J s x j _ _ u
  exact (Runs.empty.both u).cast (fun _ => (num_succ _).symm)

theorem times (h : Count t a) (k : Count t b) : Count t (fun i => a i * b i) := by
  refine ⟨Runs.repeat b (fun i j => num (a i*j)) k.read k.bound
    (Runs.empty.cast (by simp)) ?_, h.bound.times k.bound⟩
  intro J s x j le _ u
  have B : Fits s (fun i => a (x i)*j i) :=
    ((h.bound.times k.bound).pull x).mono (fun i => Nat.mul_le_mul_left _ (le i).le)
  exact ((Count.mk u B).plus (h.pull x)).read.cast (fun _ => congrArg num (Nat.mul_succ _ _).symm)

theorem sub (h : Count t a) (k : Count t b) : Count t (fun i => a i - b i) :=
  ⟨(h.read.slide k.read k.bound).cast (fun _ => right_num _ _),
    h.bound.mono (fun _ => Nat.sub_le ..)⟩

theorem le (h : Count t a) (k : Count t b) :
    Runs t (fun i => Cell.flag (decide (a i ≤ b i))) := by
  refine (h.sub k).read.blank.cast (fun i => ?_)
  simp only [← Nat.sub_eq_zero_iff_le]
  cases a i - b i <;> simp

theorem lt (h : Count t a) (k : Count t b) :
    Runs t (fun i => Cell.flag (decide (a i < b i))) := h.succ.le k

theorem eq (h : Count t a) (k : Count t b) :
    Runs t (fun i => Cell.flag (decide (a i = b i))) := by
  apply (Runs.cond (h.le k) (k.le h) (Runs.literal (Cell.flag false))).cast
  intro i
  simp only [decide_eq_true_eq]
  split <;> rename_i hl
  · exact congrArg Cell.flag (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega))
  · simp [show a i ≠ b i by omega]

theorem pow (h : Count t a) (k : Count t b) (ha : ∀ i, 0 < a i)
    (bound : Fits t (fun i => a i ^ b i)) : Count t (fun i => a i ^ b i) := by
  refine ⟨Runs.repeat b (fun i j => num (a i^j)) k.read k.bound
    ((Count.const 1).read.cast (fun _ => congrArg num (pow_zero _).symm)) ?_,bound⟩
  intro J s x j le _ u
  have B : Fits s (fun i => a (x i)^j i) :=
    (bound.pull x).mono (fun i => Nat.pow_le_pow_right (ha _) (le i).le)
  exact ((Count.mk u B).times (h.pull x)).read.cast (fun _ => congrArg num (pow_succ _ _).symm)

end Count

#print axioms Count.pow

end Hazard.Machine
