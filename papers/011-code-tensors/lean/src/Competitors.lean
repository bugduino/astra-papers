import Light
import AgreeSites

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [DecidableEq A] {I L : Finset R}
  {n r t : ℕ} {J : Fin n ↪ R}

namespace HalfCode
variable (C : HalfCode R A r)
def competitors (I : Finset R) (S : R → Finset A) (J : Fin n ↪ R)
    {L : Finset R} (x : R → A) (T : Finset ↥L) (D : Finset (Fin n)) :=
  univ.filter (fun y : ↥C.words => kept I S y.val ∧
    readRows T (C.read L y) = readRows T (readRows L x) ∧ diffAt (x ∘ J) (y.val ∘ J) = D)

theorem competitors_card (s : Remaining I L J r)
    (hr : n+t=r) {T : Finset ↥L} (ht : T.card = t)
    {D : Finset (Fin n)} {U : Finset R} (hu : U ⊆ I) (hc : U.card = D.card)
    (x : R → A) (S : R → Finset A) :
    (C.competitors I S J x T D).card ≤ ∏ i ∈ U, (S i).card := by
  let V := C.competitors I S J x T D
  let f (y : ↥V) (i : ↥U) : ↥(S i.val) :=
    ⟨y.val.val i.val, (mem_filter.mp y.property).2.1 i.val (hu i.property)⟩
  have H : Function.Injective f := by
    intro y z e
    obtain ⟨a,b⟩ := (mem_filter.mp y.property).2.2
    obtain ⟨c,d⟩ := (mem_filter.mp z.property).2.2
    exact Subtype.ext (C.distinguish s hr ht hu hc x _ _ a c b d
      (funext fun i => congrArg Subtype.val (congrFun e i)))
  have E := Fintype.card_le_of_injective f H
  rw [Fintype.card_pi,Fintype.card_coe] at E
  simpa only [V,Fintype.card_coe,prod_coe_sort U (fun i => (S i).card)] using E

theorem competitors_cost (s : Remaining I L J r)
    (hr : n+t=r) (hn : I.card = n) (x : R → A) (S : R → Finset A)
    {θ : ℝ} (pos : 0 ≤ θ) (one : ∏ i ∈ I, θ * (S i).card ≤ 1)
    {T : Finset ↥L} (ht : T.card = t) (D : Finset (Fin n)) :
    ((C.competitors I S J x T D).card : ℝ) * θ^D.card ≤ 1 := by
  obtain ⟨U,hu,hc,H⟩ := light I (fun i => θ * (S i).card) (fun _ _ => by positivity) one
    D.card (by rw [hn]; simpa using card_le_univ D)
  have E := C.competitors_card s hr ht hu hc x S
  rw [prod_mul_distrib,prod_const,hc, mul_comm] at H
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast E) (pow_nonneg pos _)) H

end HalfCode
end Candidate
