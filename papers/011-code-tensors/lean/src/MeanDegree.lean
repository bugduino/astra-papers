import Agreement
import ClashCount
import GreedyMass
noncomputable section
namespace Candidate.Switch
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [AddCommGroup A] [Fintype V] [DecidableEq V] {r : ℕ}
variable {M : LinearHalf R A r} {Tag : Type} [Fintype Tag] (P : Switch M Tag)
variable {x : V → R → A}

theorem count_group (h : Separates r x) (i : V) (S : Finset R) :
    ∑ j ∈ groupAt x i S, (P.events (x i) (x j)).card ≤
    Fintype.card (Scramble R A) * overhead R Tag := by
  by_cases hn : (groupAt x i S).Nonempty
  · obtain ⟨u,hu,mem,h0⟩ := offsets M h i S hn
    have H (j) (hj : j ∈ groupAt x i S) :=
      P.count (x i) (x j) u hu mem (fun k a ha => h0 k a (by
        rw [← (mem_filter.mp hj).2.2]
        exact mem_filter.mpr ⟨mem_univ _,ha⟩))
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hn)
    rw [sum_mul]
    have E := sum_le_sum H
    rw [Fintype.card_coe,sum_const,smul_eq_mul,mul_comm (groupAt x i S).card] at E
    exact E
  · simp [not_nonempty_iff_eq_empty.mp hn]

def maxMean (R Tag : Type) [Fintype R] [DecidableEq R] [Fintype Tag] :=
  Fintype.card (Finset R) * overhead R Tag

theorem total_degree (h : Separates r x) (i : V) :
    ∑ π : Scramble R A, (neighbours (fun j k =>
      P.Clash (twist π (x j)) (twist π (x k))) i).card ≤
    Fintype.card (Scramble R A) * maxMean R Tag := by
  have E : ∑ π : Scramble R A, (neighbours (fun j k =>
        P.Clash (twist π (x j)) (twist π (x k))) i).card =
      ∑ S : Finset R, ∑ j ∈ groupAt x i S, (P.events (x i) (x j)).card := by
    simp only [neighbours,groupAt,events,card_filter, sum_filter]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj]
    · simp [hj]
  rw [E]
  apply (sum_le_sum (s := univ) (fun S _ => P.count_group h i S)).trans
  rw [sum_const,card_univ,smul_eq_mul,maxMean]
  exact (mul_left_comm _ _ _).le

end Candidate.Switch
