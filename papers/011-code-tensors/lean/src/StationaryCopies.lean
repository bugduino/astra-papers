import Levels
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [DecidableEq A] [Fintype V] [DecidableEq V] {r n : ℕ}

def wordCopies (u : V → R → A) (v : Fin n → V) : R → Fin n → A :=
  fun i b => u (v b) i

def wtCopies (w : V → ℝ) (v : Fin n → V) := ∏ b, w (v b)

def hist (v : Fin n → V) (i : V) : Fin (n+1) :=
  ⟨(univ.filter (fun b => v b = i)).card,Nat.lt_succ_of_le
    ((card_filter_le _ _).trans (by rw [card_univ,Fintype.card_fin]))⟩

omit [DecidableEq A] in
theorem wtCopies_hist (w : V → ℝ) (v : Fin n → V) :
    wtCopies w v = ∏ i, w i ^ (hist v i).val := by
  unfold wtCopies
  rw [← prod_fiberwise univ v]
  apply prod_congr rfl
  intro i _
  change _ = w i ^ (univ.filter (fun b => v b = i)).card
  rw [← prod_const]
  exact prod_congr rfl (fun b hb => congrArg w (mem_filter.mp hb).2)

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem copy_eq {u : V → R → A} {S : Finset R} {i j : Fin n → V}
    (E : readRows S (wordCopies u i) = readRows S (wordCopies u j)) (b : Fin n) :
    readRows S (u (i b)) = readRows S (u (j b)) :=
  funext fun a => congrFun (congrFun E a) b

omit [DecidableEq V] in
theorem marginal.copies {u : V → R → A} {w : V → ℝ} {m : ℝ} (H : marginal r u w m)
    (n : ℕ) : marginal r (wordCopies (n := n) u) (wtCopies w) (m^n) := by
  intro i S hs
  let f (b : Fin n) (j : V) := if readRows S (u (i b)) = readRows S (u j)
    then w j ^ 2 else 0
  have B (b : Fin n) : ∑ j, f b j ≤ m := by
    simpa only [f,sum_filter] using H (i b) S hs
  have pos (b : Fin n) (j : V) : 0 ≤ f b j := by unfold f; split <;> positivity
  have E := prod_le_prod (s := univ) (fun b _ => sum_nonneg fun j _ => pos b j)
    (fun b _ => B b)
  rw [Fintype.prod_sum,prod_const,card_univ,Fintype.card_fin] at E
  apply le_trans _ E
  rw [sum_filter]
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    rw [wtCopies,← prod_pow]
    exact le_of_eq (prod_congr rfl fun b _ => (if_pos (copy_eq h b)).symm)
  · exact prod_nonneg fun b _ => pos b (j b)

end Candidate
