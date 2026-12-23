import StackProgram

/-! A fold is two loops. Descend the spine, saving heads. Then
process them in reverse, constructing precisely the two argument
pairs of each pointer-machine visit. -/
namespace Hazard.Machine.Binary

variable {M e p t : ℕ} {u x w : Cell} {c : Code} {v : Out}

def frame (v : Out) (e l : ℕ) :=
  let a := alloc v.heap l v.ptr
  alloc a.heap e a.ptr

theorem up_ok (C : Implements (emit c) (execute c))
    (X : Reads v.heap v.ptr x) (E : Reads v.heap e u) (W : Reads v.heap p w)
    (L : Legal M v.heap)
    (G : (execute c (frame v e p).heap (frame v e p).ptr).heap.length ≤ M)
    (d s f i o : Bits) :
    let b := frame v e p
    let r := execute c b.heap b.ptr
    Legal M r.heap ∧
    Can (upStep (emit c)) (mem v.heap (word v.ptr d) (word e s) (true::word p f) i o)
      (mem r.heap (word r.ptr d) (word e s) f i o) (rate M * r.time + 80*chunk M) := by
  let a := alloc v.heap p v.ptr
  let b := frame v e p
  have A := allocate W X
  have B := allocate (E.later A.grows) A.result
  have T := simulate c B.result
  have g₂ : b.heap.length ≤ M := T.grows.length_le.trans G
  have g₁ : a.heap.length ≤ M := B.grows.length_le.trans g₂
  have g₀ := A.grows.length_le.trans g₁
  have el := E.bound.trans g₀
  have pl := W.bound.trans g₀
  have L₁ : Legal M a.heap := L.add pl (X.bound.trans g₀)
  have L₂ : Legal M b.heap := L₁.add el (A.result.bound.trans g₁)
  obtain ⟨good,body⟩ := C B.result L₂ G
  have := small M
  refine ⟨good,?_⟩
  have first := feed_ok L g₀ pl (X.bound.trans g₀) d (word e s) f i o
  have second := feed_ok L₁ g₁ el (A.result.bound.trans g₁) d (word e s) f i o
  exact ((rmF _ _ _ _ _ _).seq ((fromFold_ok _ _ _ _ _ _ _ _ p).seq
    (first.seq ((copyS_ok _ _ _ _ _ _ _ _ e).seq
      (second.seq (body d (word e s) f i o)))))).mono (by simp only [frame]; omega)

theorem walk (C : Implements (emit c) (execute c))
    (X : Reads v.heap v.ptr x) (E : Reads v.heap e u)
    (W : Reads v.heap p w) (L : Legal M v.heap) (P : p ≤ t)
    (G : (visit (execute c) e v t p).heap.length ≤ M)
    (d s f i o : Bits) :
    let r := visit (execute c) e v t p
    Legal M r.heap ∧ ∃ fs a b,
      Can down (mem v.heap (word p d) (word v.ptr (word e s)) f i o)
        (mem v.heap (word 0 d) (word v.ptr (word e s)) fs i o) a ∧
      (∀ target t', Can (up (emit c)) (mem r.heap (word r.ptr d) (word e s) f i o) target t' →
        Can (up (emit c)) (mem v.heap (word v.ptr d) (word e s) fs i o) target (b+t')) ∧
      a + b + rate M * v.time ≤ rate M * r.time := by
  have K := cheap M
  have V : Tracks v.heap v (x,v.time) := ⟨List.prefix_refl _,X,rfl,Nat.le_add_right _ _⟩
  induction W generalizing f t with
  | nil =>
    cases t <;> simp only [visit,if_true,Out.more,Nat.mul_succ] <;>
      exact ⟨L,_,1,0,.done rfl,fun _ _ h => by simpa using h,by omega⟩
  | @pair j l r y z H lo hi Y Z iy iz =>
    cases t with
    | zero => omega
    | succ t =>
      have R := hi.trans (Nat.le_of_succ_le_succ P)
      let a := visit (execute c) e v t r
      let b := frame a e l
      let q := execute c b.heap b.ptr
      have A := visit_ok (simulate c) E V Z t R
      have B := allocate (Y.later A.1) A.2.result
      have D := allocate (E.later (A.1.trans B.grows)) B.result
      have T := simulate c D.result
      rw [visit,if_neg (Nat.succ_ne_zero _)] at G ⊢
      simp only [view,H,Option.getD_some] at G ⊢
      change q.heap.length ≤ M at G
      have g₁ : a.heap.length ≤ M :=
        (B.grows.trans (D.grows.trans T.grows)).length_le.trans G
      have g₀ := A.1.length_le.trans g₁
      obtain ⟨L₁,fs,h,k,loRun,hiRun,time⟩ := iz R g₁ (true::word l f)
      obtain ⟨L₂,step⟩ := up_ok C A.2.result (E.later A.1) (Y.later A.1) L₁ G d s f i o
      have advance := down_ok H L g₀ d (word v.ptr (word e s)) f i o
      have left := Can.more (b:=hasD) rfl advance loRun
      refine ⟨L₂,fs,_,k+(rate M*q.time+80*chunk M+1),left,?_,?_⟩
      · intro target t' tail
        have rest := Can.more (b:=hasF) rfl step tail
        rw [add_assoc k,add_assoc (rate M*q.time+80*chunk M),add_comm 1 t',
          ← add_assoc (rate M*q.time+80*chunk M)]
        exact hiRun _ _ rest
      · change h+k+rate M*v.time ≤ rate M*a.time at time
        change 30*chunk M+h+1+(k+(rate M*q.time+80*chunk M+1))+rate M*v.time ≤
          rate M*(q.time+(a.time+6))
        rw [Nat.mul_add,Nat.mul_add]
        omega

end Hazard.Machine.Binary
