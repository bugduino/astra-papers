import StackFold

/-! The bit implementation agrees with the full pointer interpreter,
including its heap layout. M is a proof bound on the final heap. -/
namespace Hazard.Machine.Binary

variable {a b c : Code}

theorem fold_ok (A : Implements (emit a) (execute a)) (B : Implements (emit b) (execute b))
    (C : Implements (emit c) (execute c)) :
    Implements (emit (.fold a b c)) (execute (.fold a b c)) := by
  intro g e M u R L G
  let v := execute a g e
  let w := execute b v.heap e
  let q := visit (execute c) e w v.ptr v.ptr
  have V := simulate a R
  have W := simulate b (R.later V.grows)
  have E := R.later (V.grows.trans W.grows)
  have X := V.result.later W.grows
  have Q := visit_ok (simulate c) (R.later V.grows) W X _ le_rfl
  change q.heap.length ≤ M at G
  have gw : w.heap.length ≤ M := Q.1.length_le.trans G
  have gv : v.heap.length ≤ M := W.grows.length_le.trans gw
  have ge := R.bound.trans (V.grows.length_le.trans gv)
  obtain ⟨L₁,ra⟩ := A R L gv
  obtain ⟨L₂,rb⟩ := B (R.later V.grows) L₁ gw
  have K := cheap M
  have Y : w.ptr ≤ M := W.result.bound.trans gw
  have LW : Legal M q.heap := (walk C W.result E X L₂ le_rfl G [] [] [] [] []).1
  refine ⟨LW,fun d s f i o => ?_⟩
  obtain ⟨_,fs,h,k,lo,hi,t⟩ := walk C W.result E X L₂ le_rfl G d s (false::f) i o
  have finish := hi (mem q.heap (word q.ptr d) (word e s) (false::f) i o) 1 (.done rfl)
  have stop := (rmF (g:=q.heap) false (word q.ptr d) (word e s) f i o).seq
    ((restore_ok _ _ _ _ _ _ _ _ e).seq (discard_ok _ _ _ _ _ _ _ _ e))
  have post := (rmD _ _ _ _ _).seq ((restore_ok _ _ _ _ _ _ _ _ w.ptr).seq (finish.seq stop))
  have body := (save_ok _ _ _ _ _ _ _ _ w.ptr).seq ((putF false _ _ _ _ _).seq (lo.seq post))
  have init := (copyD_ok _ _ _ _ _ _ _ _ e).seq ((ra d (word e s) f i o).seq
    ((copyS_ok _ _ _ _ _ _ _ _ e).seq ((rb (word v.ptr d) (word e s) f i o).seq body)))
  apply init.mono
  change h+k+rate M*w.time ≤ rate M*q.time at t
  change _ ≤ rate M*(q.time+(v.time+1))
  rw [Nat.mul_add,Nat.mul_succ]
  dsimp only [v,w,q] at *
  omega

theorem implements (code : Code) : Implements (emit code) (execute code) := by
  induction code with
  | fold a b c A B C => exact fold_ok A B C
  | val =>
    intro g e M u R L G
    have := cheap M
    exact ⟨L,fun _ _ _ _ _ => (leave _ _ _ _ _).mono (by simp only [execute,mul_one]; omega)⟩
  | empty =>
    intro g e M u R L G
    have := cheap M
    have E : e ≤ M := R.bound.trans G
    refine ⟨L,fun d s f i o => ?_⟩
    exact ((discard_ok _ _ _ _ _ _ _ _ e).seq (nullD _ _ _ _ _)).mono
      (by simp only [execute,mul_one];omega)
  | fst a A =>
    intro g e M u R L G
    have V := simulate a R
    obtain ⟨L₁,ra⟩ := A R L G
    have := cheap M
    refine ⟨L₁,fun d s f i o => ?_⟩
    exact ((ra d s f i o).seq (project_ok V.result L₁ G d s f i o).1).mono
      (by simp only [execute,Nat.mul_succ];omega)
  | snd a A =>
    intro g e M u R L G
    have V := simulate a R
    obtain ⟨L₁,ra⟩ := A R L G
    have := cheap M
    refine ⟨L₁,fun d s f i o => ?_⟩
    exact ((ra d s f i o).seq (project_ok V.result L₁ G d s f i o).2).mono
      (by simp only [execute,Nat.mul_succ];omega)
  | seq a b A B =>
    intro g e M u R L G
    have V := simulate a R
    have W := simulate b V.result
    obtain ⟨L₁,ra⟩ := A R L (W.grows.length_le.trans G)
    obtain ⟨L₂,rb⟩ := B V.result L₁ G
    have := cheap M
    exact ⟨L₂,fun d s f i o => ((ra d s f i o).seq (rb d s f i o)).mono
      (by simp only [execute,Out.more,Nat.mul_add,Nat.mul_one];omega)⟩
  | cons a b A B =>
    intro g e M u R L G
    have V := simulate a R
    have W := simulate b (R.later V.grows)
    have T := allocate (V.result.later W.grows) W.result
    have gw := T.grows.length_le.trans G
    have gv := W.grows.length_le.trans gw
    have ge := R.bound.trans (V.grows.length_le.trans gv)
    obtain ⟨L₁,ra⟩ := A R L gv
    obtain ⟨L₂,rb⟩ := B (R.later V.grows) L₁ gw
    have X := V.result.bound.trans gv
    have Y := W.result.bound.trans gw
    have := cheap M
    refine ⟨L₂.add X Y,fun d s f i o => ?_⟩
    have last := (rb (word (execute a g e).ptr d) s f i o).seq (make_ok _ _ _ _ _ L₂ gw X Y)
    exact ((copyD_ok _ _ _ _ _ _ _ _ e).seq ((ra d (word e s) f i o).seq
      ((restore_ok _ _ _ _ _ _ _ _ e).seq last))).mono
      (by simp only [execute,Out.more,alloc,Nat.mul_add,Nat.mul_one];omega)
  | test a b c A B C =>
    intro g e M u R L G
    have V := simulate a R
    have E := R.later V.grows
    have := cheap M
    simp only [execute,Out.more,emit] at G ⊢
    split at G
    · rename_i h
      rw [if_pos h]
      have T := simulate c E
      have gv := T.grows.length_le.trans G
      have ge := E.bound.trans gv
      obtain ⟨L₁,ra⟩ := A R L gv
      obtain ⟨L₂,rc⟩ := C E L₁ G
      refine ⟨L₂,fun d s f i o => ?_⟩
      have front := ra d (word e s) f i o
      rw [h] at front
      have endC := (discard_ok _ _ _ _ _ _ _ _ 0).seq
        ((restore_ok _ _ _ _ _ _ _ _ e).seq (rc d s f i o))
      refine ((copyD_ok _ _ _ _ _ _ _ _ e).seq (front.seq
        (Can.no (b:=hasD) rfl endC))).mono ?_
      simp only [Nat.mul_add,Nat.mul_one];omega
    · rename_i h
      rw [if_neg h]
      have T := simulate b E
      have gv := T.grows.length_le.trans G
      have ge := E.bound.trans gv
      obtain ⟨L₁,ra⟩ := A R L gv
      obtain ⟨L₂,rb⟩ := B E L₁ G
      refine ⟨L₂,fun d s f i o => ?_⟩
      have front := ra d (word e s) f i o
      obtain ⟨j,J⟩ := Nat.exists_eq_succ_of_ne_zero h
      have P := V.result.bound.trans gv
      rw [J] at front P
      have endB := (discard_ok _ _ _ _ _ _ _ _ (j+1)).seq
        ((restore_ok _ _ _ _ _ _ _ _ e).seq (rb d s f i o))
      refine ((copyD_ok _ _ _ _ _ _ _ _ e).seq (front.seq
        (Can.yes (b:=hasD) rfl endB))).mono ?_
      simp only [Nat.mul_add,Nat.mul_one];omega

#print axioms implements

end Hazard.Machine.Binary
