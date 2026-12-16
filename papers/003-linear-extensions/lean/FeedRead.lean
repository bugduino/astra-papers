import FeedControl

/-! A complete bit read with a return to the same work row. At the end
of a block the extra return step replaces the skip step. -/
namespace Study003.Feed
open Blocks Sweep Tape Gates
variable {Q I : Type} {k : ℕ} (p : Port Q I)
    (e : Alphabet (Cell (Column I)) k) (hk : 0 < k)
    {q : Q} {j : Fin k} {a : Letter k} {v u : List (Letter k)}

theorem extend (s : Q) (l : List (Letter k)) :
    spot s l [] = spot s l [zero] := pad (plain k) s l

theorem leftBlank' (s : Q) (l : List (Letter k)) (a : Letter k) :
    spot s l [a] = spot s l [a,zero] := by
  unfold spot atHead
  congr 1
  funext i
  cases i with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  | negSucc n => rfl

theorem start {w : ℕ} (xs : List Bool) (x : Env w) :
    (step (unit p e hk))^[3] (mirror (init (reflect (unit p e hk)) (load xs w) x)) =
      spot (.enter p.start ⟨0,hk⟩) (strip 0 (chunks k (input xs (List.ofFn x)))) [] := by
  rw [Function.iterate_succ_apply, inward _ hk xs x .pad (fun _ => rfl),
    extend,Function.iterate_succ_apply,
    Feed.right _ _ _ (q':=.guard) (b:=zero) rfl]
  rw [extend]
  exact Feed.right _ _ [] (a:=zero) rfl

theorem outward (d : ℕ) (go : p.stop q = none) (read : p.pull q = true) :
    (step (unit p e hk))^[2+d] (spot (.enter q j) (strip d (a::u)) v) =
      spot (.seek q j) (a::u) (zero :: gap d (zero::v)) := by
  have H (c : Letter k) : (unit p e hk).act (.enter q j) c = (.pass q j,c,.left) := by
    simp [unit,act,go,read]
  have first : step (unit p e hk) (spot (.enter q j) (strip d (a::u)) v) =
      spot (.pass q j) (gap d (zero::a::u)) (zero::v) := by
    cases v with
    | nil =>
      rw [extend (.enter q j : Stage Q I k)]
      have l := Feed.left _ zero (gap d (zero::a::u)) [] (H zero)
      rw [strip,l]
      exact (Feed.leftBlank' _ _ _).symm
    | cons c v => exact Feed.left _ _ _ _ (H c)
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_succ_apply,first,
    Function.iterate_one,toward _ _ _ (q':=.seek q j) (b:=zero) (by simp [gap]) rfl]
  exact seek p e hk _ _ _ _ _

theorem fetch (d : ℕ) {b : Bool} {xs : List Bool}
    (go : p.stop q = none) (read : p.pull q = true) (h : Packed j u (b::xs)) :
    ∃ (j' : Fin k) (d' : ℕ) (u' : List (Letter k)), d' ≤ d+1 ∧ Packed j' u' xs ∧
      (step (unit p e hk))^[2*d+6] (spot (.enter q j) (strip d u) v) =
        spot (.give q j' b) (strip d' u') v := by
  obtain ⟨a,r,rfl,rfl,more,last⟩ := peel h
  rw [show 2*d+6 = (d+1+1+1+1)+(2+d) by omega,
    Function.iterate_add_apply,outward p e hk d go read]
  by_cases hj : j.val+1 < k
  · let i : Fin k := ⟨j.val+1,hj⟩
    refine ⟨i,d,a::r,by omega,more hj,?_⟩
    have H : (unit p e hk).act (.seek q j) zero = (.read q j,zero,.left) := by
      simp [unit,act,zero,hj]
    have R : (unit p e hk).act (.read q j) a = (.skip q i (a j),a,.right) := by
      simp [unit,act,hj,i]
    rw [Function.iterate_succ_apply,Feed.left _ _ _ _ H,
      Function.iterate_succ_apply,Feed.right _ _ _ R,Function.iterate_succ_apply,
      Feed.right _ _ _ (q':=.home q i (a j)) (b:=zero) rfl]
    exact home _ _ _ _ _ _ _ _ _
  · let i : Fin k := ⟨0,hk⟩
    refine ⟨i,d+1,r,le_rfl,last (by omega),?_⟩
    have H : (unit p e hk).act (.seek q j) zero = (.read q j,mark,.left) := by
      simp [unit,act,zero,hj]
    have R : (unit p e hk).act (.read q j) a = (.home q i (a j),zero,.right) := by
      simp [unit,act,hj,i]
    rw [Function.iterate_succ_apply,Feed.left _ _ _ _ H,
      Function.iterate_succ_apply,Feed.right _ _ _ R,← gap_succ]
    exact home _ _ _ _ _ _ _ _ _

end Study003.Feed
