import PairComposition

/-! Dynamic construction of the balanced hash tree. For each target
w store all domain sizes up to 36w². Children only read earlier rows. -/
namespace Hazard.Machine
open Cell Build Tables Hash

variable {I J : Type} {t : Task I} {s : Task J} {m n k l w : I → ℕ}

namespace Square

def row (w : ℕ) := array (n:=36*w^2+1) (fun j =>
  if hw : 0 < w then maps (square w j.val hw (Nat.le_of_lt_succ j.isLt)).val else nil)

theorem length {w m : ℕ} (hw : 0 < w) (hm : m ≤ 36*w^2) :
    (square w m hw hm).val.length ≤ 2^(32*w) := by
  rw [← Costed.tree_eq w w m hw le_rfl hm]
  exact Costed.tree_len _ _ _ _ le_rfl hm

theorem node {w m : ℕ} (hw : 1 < w) (hm : 1 < m) (room : m ≤ 36*w^2) :
    (square w m (by omega) room).val =
    (Costed.branch m (show 0 < w by omega) hm (show w/2+(w-w/2)=w by omega)
      (square (w/2) (bins w) (by omega) (Costed.child_room (by omega) (by omega))).val
      (square (w-w/2) (bins w) (by omega) (Costed.child_room (by omega) (by omega))).val).out := by
  rw [← Costed.tree_eq (w+1) w m _ (by omega) room,Costed.tree,dif_neg (by omega : w ≠ 1),
    dif_neg (by omega : ¬m ≤ 1)]
  simp only
  rw [Costed.tree_eq _ _ _ _ (by omega) (Costed.child_room (by omega) (by omega)),
    Costed.tree_eq _ _ _ _ (by omega) (Costed.child_room (by omega) (by omega))]

theorem get (h : Runs t (fun i => row (w i))) (hw : ∀ i, 0 < w i)
    (M : Count t m) (hm : ∀ i, m i ≤ 36*w i^2) :
    Runs t (fun i => maps (square (w i) (m i) (hw i) (hm i)).val) := by
  have E := h.atIndex (f:=fun i (j : Fin (36*w i^2+1)) =>
      if u : 0 < w i then maps (square (w i) j.val u (Nat.le_of_lt_succ j.isLt)).val else nil)
    (j:=fun i => ⟨m i,Nat.lt_succ_of_le (hm i)⟩) M
  exact E.cast fun i => by simp only [dif_pos (hw i)]

theorem trivial_row (M : Count t m) (hw : ∀ i, 0 < w i)
    (hm : ∀ i, m i ≤ 36*w i^2) (easy : ∀ i, w i = 1 ∨ m i ≤ 1) :
    Runs t (fun i => maps (square (w i) (m i) (hw i) (hm i)).val) := by
  have R := Runs.buildArray (fun i (_ : Fin (m i)) => num 0) M
    (fun _ _ _ => Runs.literal (num 0))
  apply (R.both Runs.empty).cast
  intro i
  rw [← Costed.tree_eq (w i+1) (w i) (m i) (hw i) (Nat.le_succ _) (hm i)]
  rw [Costed.tree]
  split <;> try rfl
  split
  · rfl
  · have := easy i; omega

theorem recurse (W : Count t w) (M : Count t m) (hw : ∀ i, 1 < w i)
    (hm : ∀ i, 1 < m i) (room : ∀ i, m i ≤ 36*w i^2)
    (exp : Fits t (fun i => 2^(32*w i))) (P : Earlier t (fun _ => row) w) :
    Runs t (fun i => maps (square (w i) (m i) (by have := hw i; omega) (room i)).val) := by
  let k (i : I) := w i/2
  let l (i : I) := w i-w i/2
  have pos (i) : 0 < w i := by have := hw i; omega
  have K : Count t k := W.div (Count.const 2) (fun _ => by decide)
  have L : Count t l := W.sub K
  have B := W.bins pos
  have sub (a : I → ℕ) (H : Count t a) (lo : ∀ i, 0 < a i)
      (hi : ∀ i, a i < w i) (le : ∀ i, w i ≤ 3*a i) :
      let F (i) := (square (a i) (bins (w i)) (lo i) (Costed.child_room (pos i) (le i))).val
      Runs t (fun i => maps (F i)) ∧ Fits t (fun i => (F i).length) :=
    ⟨get (P (.refl _) _ H hi) lo B (fun i => Costed.child_room (pos i) (le i)),
      exp.mono fun i => (length _ _).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (hi i).le))⟩
  have X := sub k K (fun i => by have := hw i;unfold k;omega)
    (fun i => by have := hw i;unfold k;omega) (fun i => by have := hw i;unfold k;omega)
  have Y := sub l L (fun i => by have := hw i;unfold l;omega)
    (fun i => by have := hw i;unfold l;omega) (fun i => by have := hw i;unfold l;omega)
  apply (Runs.fork (l:=l) (fun i => by unfold l k;omega) M K W hm pos X.1 X.2 Y.1 Y.2).cast
  intro i
  rw [node (hw i) (hm i)]

theorem build (W : Count t w) (exp : Fits t (fun i => 2^(32*w i))) :
    Runs t (fun i => row (w i)) := by
  apply Runs.memo (fun _ => row) W
  intro J s a k K le earlier
  have D := ((Count.const 36).times (K.fixedPow 2)).succ
  unfold row
  apply Runs.buildArray _ D
  intro L l b j M
  apply Runs.casesOnBit ((Count.const 0).lt (K.pull b))
  · intro R r d pos
    let y := b.comp d
    have H (i : R) : 0 < k (y i) := of_decide_eq_true (pos i)
    let m (i : R) := (j (d i)).val
    have room (i) : m i ≤ 36*k (y i)^2 := Nat.le_of_lt_succ (j (d i)).isLt
    suffices Z : Runs r (fun i => maps (square (k (y i)) (m i) (H i) (room i)).val) from
      Z.cast (fun i => by simp only [dif_pos (of_decide_eq_true (pos i))];rfl)
    apply Runs.casesOnBit (((K.pull y).eq (Count.const 1)).or ((M.pull d).le (Count.const 1)))
    · intro T q z easy
      exact trivial_row ((M.pull d).pull z) (fun _ => H _) (fun _ => room _)
        (fun i => by simpa [m,y] using easy i)
    · intro T q z hard
      have hh (i : T) : k (y (z i)) ≠ 1 ∧ 1 < m (z i) := by
        simpa [m,y] using hard i
      let g := y.comp z
      have P : Earlier q (fun _ => row) (fun i => k (g i)) :=
        fun ⦃_ _⦄ c => earlier (g.comp c)
      exact recurse (K.pull g) ((M.pull d).pull z)
        (fun i => by change 1 < k (y (z i)); have := H (z i);have := (hh i).1;omega)
        (fun i => (hh i).2) (fun i => room (z i))
        ((exp.pull (a.comp g)).mono (fun i => Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (le _)))) P
  · intro R r d neg
    exact Runs.empty.cast fun i => by simp only [dif_neg (of_decide_eq_false (neg i))]

#print axioms build

end Square
end Hazard.Machine
