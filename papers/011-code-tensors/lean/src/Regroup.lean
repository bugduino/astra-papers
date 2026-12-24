import StationaryGap
import AnyReference
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A B V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {r n : ℕ}

theorem grouped_rate (size : Fintype.card R = 2*r) (hn : 0 < n) (hsize : Fintype.card R ≤ n)
    (u : V → R → A) (lab : V → B)
    (unique : ∀ i j, share r u i j → lab i = lab j → i=j)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (w : V → ℝ)
    (H : marginal r u w m) (x : (R → A) × B → ℂ)
    (cap : StationaryCap r (auxTensor x n) (p^n)) :
    (∑ i, w i * ‖x (u i, lab i)‖)^2 ≤ m * p * mass x := by
  obtain ⟨g,⟨M⟩⟩ := grouped_reference (A := A) size hn hsize
  letI : AddCommGroup (Fin n → A) := g
  have uq (i j : Fin n → V) (E : share r (wordCopies u) i j)
      (e : lab ∘ i = lab ∘ j) : i=j := by
    obtain ⟨S,hs,h⟩ := E
    exact funext fun b => unique _ _ ⟨S,hs,copy_eq h b⟩ (congrFun e b)
  have E := M.stationary_rate (wordCopies (n := n) u) (fun i => lab ∘ i)
    uq (pow_nonneg hm n) (pow_nonneg hp n) (wtCopies w) (H.copies n) (auxTensor x n) cap
  rw [auxTensor_overlap,auxTensor_mass,← pow_mul,mul_comm n 2,pow_mul,← mul_pow,← mul_pow] at E
  exact le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (mul_nonneg hm hp) (mass_nn _)) E
end Candidate
