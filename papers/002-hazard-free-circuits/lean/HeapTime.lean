import Heap

/-! The address machine has the same clock as the tree semantics.
A bound on new cells is propagated through each instruction. -/
namespace Hazard.Machine
open Cell

variable {h : Heap} {e p : ℕ} {x y : Cell} {u v : Out} {m n : ℕ}
    {f : Proc} {a : Action}

theorem Tracks.body (z : Tracks h u (x,m)) (E : Reads h e y)
    {w : Cell} (W : Reads u.heap p w) (step : Simulates f a) :
    let r := alloc u.heap p u.ptr
    let s := alloc r.heap e r.ptr
    let q := a (Cell.pair y (Cell.pair w x))
    Tracks h ((f s.heap s.ptr).more (u.time+6)) (q.1,m+q.2+6) := by
  have R := allocate W z.result
  have S := allocate (E.later (z.grows.trans R.grows)) R.result
  have Q := step S.result
  refine ⟨z.grows.trans (R.grows.trans (S.grows.trans Q.grows)),Q.result,?_,?_⟩
  · simp only [Out.more,Q.clock,z.clock]
    omega
  · have A := z.space
    have B := R.space
    have C := S.space
    have D := Q.space
    simp only [Out.more,alloc] at B C D ⊢
    omega

theorem visit_ok (step : Simulates f a) (E : Reads h e y) (z : Tracks h v (x,m))
    {w : Cell} (W : Reads v.heap p w) (k : ℕ) (L : p ≤ k) :
    v.heap <+: (visit f e v k p).heap ∧
    Tracks h (visit f e v k p) (sweep a y (x,m) w.spine) := by
  induction W generalizing k with
  | nil => cases k <;> exact ⟨List.prefix_refl _,z.plus 1⟩
  | @pair i l r b c H _ hi B _ _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      have Z := ih k (hi.trans (Nat.le_of_succ_le_succ L))
      rw [visit,if_neg (Nat.succ_ne_zero _)]
      simp only [view,H,Option.getD_some,spine,sweep]
      have B' := B.later Z.1
      have R := allocate B' Z.2.result
      have S := allocate (E.later (Z.2.grows.trans R.grows)) R.result
      exact ⟨Z.1.trans (R.grows.trans (S.grows.trans (step S.result).grows)),
        Z.2.body E B' step⟩

theorem Tracks.cons (a : Tracks h u (x,m)) (b : Tracks u.heap v (y,n)) :
    Tracks h ((alloc v.heap u.ptr v.ptr).more (u.time+v.time)) (Cell.pair x y,m+n+1) := by
  have C := allocate (a.result.later b.grows) b.result
  refine ⟨a.grows.trans (b.grows.trans C.grows),C.result,?_,?_⟩
  · simp only [Out.more,alloc,a.clock,b.clock]
    omega
  · have := a.space
    have := b.space
    simp only [Out.more,alloc,List.length_append,List.length_cons,List.length_nil]
    omega

theorem simulate (code : Code) : Simulates (execute code) (run code) := by
  induction code with
  | val =>
    intro h p x R
    exact ⟨List.prefix_refl _,R,rfl,Nat.le_succ _⟩
  | empty =>
    intro h p x _
    exact ⟨List.prefix_refl _,.nil,rfl,Nat.le_succ _⟩
  | fst a ih =>
    intro h p x R
    have A := ih R
    exact ⟨A.grows,A.result.viewL,(A.plus 1).clock,(A.plus 1).space⟩
  | snd a ih =>
    intro h p x R
    have A := ih R
    exact ⟨A.grows,A.result.viewR,(A.plus 1).clock,(A.plus 1).space⟩
  | cons a b ia ib =>
    intro h p x R
    have A := ia R
    exact A.cons (ib (R.later A.grows))
  | seq a b ia ib =>
    intro h p x R
    have A := ia R
    exact A.chain (ib A.result) 1
  | test d a b id ia ib =>
    intro h p x R
    have D := id R
    have E := R.later D.grows
    rw [execute,run]
    simp only [D.result.empty]
    split
    · exact D.chain (ib E) 1
    · exact D.chain (ia E) 1
  | fold a b c ia ib ic =>
    intro h p x R
    have A := ia R
    have E := R.later A.grows
    have B := ib E
    have Z := visit_ok (f:=execute c) (a:=run c) ic E B (A.result.later B.grows) _ le_rfl
    exact A.chain Z.2 1

#print axioms simulate

end Hazard.Machine
