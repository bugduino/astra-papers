import PairScale

/-! Case splitting on a computed flag. The two subprograms are fixed
before the input is given. Each is required to meet its specification
only on the inputs on which it is executed. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {f g : I → Cell} {b : I → Bool}

def restrict (t : Task I) (P : I → Prop) : Task {i // P i} :=
  ⟨fun i => t.env i,fun i => t.base i,fun i => t.large i⟩

def narrow (t : Task I) (P : I → Prop) : Access (restrict t P) t :=
  ⟨Subtype.val,fun _ => rfl,Runs.input⟩

theorem Runs.split (h : Runs t (fun i => Cell.flag (b i)))
    (y : Runs (restrict t (fun i => b i = true)) (fun i => f i))
    (n : Runs (restrict t (fun i => b i = false)) (fun i => f i)) : Runs t f := by
  obtain ⟨p,h,a⟩ := h
  obtain ⟨q,y,c,d⟩ := y
  obtain ⟨r,n,k,l⟩ := n
  have C : Fits t (fun i => (t.base i)^c) := ⟨c,fun _ => le_rfl⟩
  have K : Fits t (fun i => (t.base i)^k) := ⟨k,fun _ => le_rfl⟩
  refine ⟨.test p q r,fun i => ?_,((a.plus (C.plus K)).plus (.const 1)).mono fun i => ?_⟩
  · cases e : b i with
    | false => simpa [run,h,e,Cell.flag] using n ⟨i,e⟩
    | true => simpa [run,h,e,Cell.flag] using y ⟨i,e⟩
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    cases e : b i with
    | false =>
      simpa only [h,e,Cell.flag,Bool.false_eq_true,if_false,if_true] using
        (show (run r (t.env i)).2 ≤ t.base i^c+t.base i^k from
        (l ⟨i,e⟩).trans (Nat.le_add_left _ _))
    | true =>
      simp only [h,e,Cell.flag,if_true,reduceCtorEq,if_false]
      exact (d ⟨i,e⟩).trans (Nat.le_add_right _ _)

theorem Runs.neg (h : Runs t (fun i => Cell.flag (b i))) :
    Runs t (fun i => Cell.flag (!b i)) :=
  h.blank.cast fun i => by cases b i <;> simp [Cell.flag]

theorem Runs.diff {m n : I → ℕ} (hm : Count t m) (hn : Runs t (fun i => num (n i))) :
    Runs t (fun i => num (m i - n i)) := by
  let f (i : I) (k : ℕ) := Cell.pair (num (n i-k)) (num (k-n i))
  have start : Runs t (fun i => f i 0) := (hn.both Runs.empty).cast fun i => by simp [f]
  have z : Runs t (fun i => f i (m i)) := by
    apply Runs.repeat m f hm.read hm.bound start
    intro J s a k _ _ u
    have H := Runs.cond u.fst.blank (Runs.empty.both u.snd) u.snd
    apply (u.fst.snd.both H).cast
    intro j
    simp only [f,left,right,decide_eq_true_eq]
    rw [← Nat.sub_sub]
    cases e : n (a j) - k j with
    | zero =>
      rw [show k j+1-n (a j) = k j-n (a j)+1 by omega]
      simp [right]
    | succ w =>
      rw [show k j+1-n (a j) = k j-n (a j) by omega]
      simp [right]
  exact z.snd

#print axioms Runs.diff

end Hazard.Machine
