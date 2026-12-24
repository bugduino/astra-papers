import StationaryTensor

/-! Stage 534, indexed version. The sole comparison premise is for full
signed codes on grouped letters after one joint local contraction. -/
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical
variable {R A B V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {r : ℕ}

def StationaryCap (r : ℕ) (x : (R → A) × B → ℂ) (p : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ z : (Fin n → B) → ℂ,
    let y := contractAux (auxTensor x n) z
    SignedCap r y (p^n * mass y)

variable [AddCommGroup A] (M : LinearHalf R A r)
include M

theorem LinearHalf.stationary_rate (u : V → R → A) (lab : V → B)
    (unique : ∀ i j, share r u i j → lab i = lab j → i=j)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (w : V → ℝ)
    (H : marginal r u w m)
    (x : (R → A) × B → ℂ) (cap : StationaryCap r x p) :
    (∑ i, w i * ‖x (u i, lab i)‖)^2 ≤ m * p * mass x := by
  let L := (packingLoss R A * 2)^2
  have lp : 0 ≤ L := sq_nonneg _
  have mx := mass_nn x
  apply remove_poly (sq_nonneg _) (by positivity)
    (show 0 ≤ 64 * (Fintype.card (Finset R) : ℝ) * L by positivity) (Fintype.card V * 2)
  filter_upwards [cap] with n hn
  have cert : AuxCap r (auxTensor x n) (L * p^n) := by
    intro z D hd
    rw [mul_assoc]
    exact M.partial_cap _ (hn z) D hd
  have uq (i j : Fin n → V) (E : share r (wordCopies u) i j)
      (e : lab ∘ i = lab ∘ j) : i=j := by
    obtain ⟨S,hs,h⟩ := E
    exact funext fun b => unique _ _ ⟨S,hs,copy_eq h b⟩ (congrFun e b)
  have F := levels M.size (wordCopies (n := n) u) (fun i => lab ∘ i)
    uq (pow_nonneg hm n) (mul_nonneg lp (pow_nonneg hp n)) (wtCopies w)
    (H.copies n) hist (fun t => ∏ i, w i ^ (t i).val) (wtCopies_hist w)
    (auxTensor x n) cert
  rw [auxTensor_overlap,auxTensor_mass,Fintype.card_fun,Fintype.card_fin] at F
  push_cast at F
  rw [← pow_mul,mul_comm n 2,pow_mul] at F
  apply F.trans
  rw [pow_mul,mul_pow,mul_pow]
  exact le_of_eq (by ring)
end Candidate
