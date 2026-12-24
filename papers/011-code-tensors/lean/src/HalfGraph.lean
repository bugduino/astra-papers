import PoolGraph
import SignedRate

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype V] [DecidableEq V] {r : ℕ}

def share (r : ℕ) (u : V → R → A) (i j : V) :=
  ∃ S : Finset R, S.card = r ∧ readRows S (u i) = readRows S (u j)

def marginal (r : ℕ) (u : V → R → A) (w : V → ℝ) (m : ℝ) :=
  ∀ i (S : Finset R), S.card = r →
    ∑ j ∈ univ.filter (fun j => readRows S (u i) = readRows S (u j)), (w j)^2 ≤ m

omit [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] in
theorem share_symm (r : ℕ) (u : V → R → A) (i j : V) : share r u i j → share r u j i := by
  rintro ⟨S,h,e⟩
  exact ⟨S,h,e.symm⟩

omit [Fintype A] [DecidableEq R] [DecidableEq V] in
theorem share_bound (r : ℕ) (u : V → R → A) (w : V → ℝ)
    {m : ℝ} (hm : 0 ≤ m) (H : marginal r u w m) (i : V) :
    ∑ j ∈ univ.filter (share r u i), (w j)^2 ≤ (Fintype.card (Finset R) : ℝ) * m := by
  let f (S : Finset R) (j : V) := if S.card = r ∧ readRows S (u i) = readRows S (u j)
    then (w j)^2 else 0
  have E (S : Finset R) : ∑ j, f S j ≤ m := by
    by_cases h : S.card = r
    · simpa only [f,h,true_and,sum_filter] using H i S h
    · simpa [f,h] using hm
  have T := sum_le_sum (s := univ) (fun S _ => E S)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at T
  apply le_trans _ T
  rw [sum_filter]
  apply sum_le_sum
  intro j _
  have hn (S) (_ : S ∈ (univ : Finset (Finset R))) : 0 ≤ f S j := by
    unfold f; split <;> positivity
  split
  · rename_i h
    obtain ⟨S,hs,eq⟩ := h
    simpa only [f,hs,eq,and_self,if_true] using single_le_sum hn (mem_univ S)
  · exact sum_nonneg hn

def PartialCap (r : ℕ) (x : (R → A) → ℂ) (v : ℝ) : Prop :=
  ∀ D : Finset (R → A), Separates r (fun y : ↥D => y.val) → (∑ y ∈ D, ‖x y‖)^2 ≤ v

omit [DecidableEq R] [Fintype A] [Fintype V] [DecidableEq V] in
theorem PartialCap.indexed {x : (R → A) → ℂ} {v : ℝ} (h : PartialCap r x v)
    (sz : Fintype.card R = 2*r) (u : V → R → A)
    (T : Finset V) (good : ∀ i ∈ T, ∀ j ∈ T, share r u i j → i=j) :
    (∑ i ∈ T, ‖x (u i)‖)^2 ≤ v := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset R)) (n := r) (by rw [card_univ,sz]; omega)
  have hi : Set.InjOn u T := fun i hi j hj e =>
    good i hi j hj ⟨S,hs,congrArg (readRows S) e⟩
  rw [← sum_image (f := fun a => ‖x a‖) hi]
  apply h
  intro U hu a b eq
  obtain ⟨i,hi',ha⟩ := mem_image.mp a.property
  obtain ⟨j,hj,hb⟩ := mem_image.mp b.property
  have ij := good i hi' j hj ⟨U,hu,by rw [ha,hb]; exact funext fun l => eq l.val l.property⟩
  exact Subtype.ext (ha.symm.trans ((congrArg u ij).trans hb))
end Candidate
