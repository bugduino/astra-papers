import Counting
namespace Astra
noncomputable section
open Classical Finset
variable {J X : Type} [Fintype J] [Fintype X]

def exchange [DecidableEq J] (j : J) (p : (J → X) × X) : (J → X) × X :=
  (fun i => if i = j then p.2 else p.1 i,p.1 j)

lemma exchange_twice [DecidableEq J] (j : J) : Function.Involutive (exchange (X:=X) j) := by
  rintro ⟨x,a⟩
  apply Prod.ext
  · funext i
    by_cases h : i = j <;> simp [exchange,h]
  · simp [exchange]

lemma average_at [DecidableEq J] {M : Type} [AddCommMonoid M] (j : J) (f : (J → X) → X → M)
    (hf : ∀ (x : J → X) a, f (exchange j (x,a)).1 a = f x a) :
    (Fintype.card X) • (∑ x : J → X, f x (x j)) = ∑ x : J → X, ∑ a, f x a := by
  let e := (exchange_twice (X:=X) j).toPerm
  have he := Equiv.sum_comp e (fun p => f p.1 (p.1 j))
  simp only [Fintype.sum_prod_type] at he
  have hv (x : J → X) a : f (e (x,a)).1 ((e (x,a)).1 j) = f x a := by
    change f (exchange j (x,a)).1 (if j = j then a else x j) = _
    rw [if_pos rfl,hf]
  simp only [hv,Finset.sum_const,Finset.card_univ,← Finset.smul_sum] at he
  exact he.symm

def visits (A : Finset X) (x : J → X) := (univ.filter fun j => x j ∈ A).card

lemma hits_total (J : Type) [Fintype J] [DecidableEq J] (A : Finset X) :
    Fintype.card X * (∑ x : J → X, visits A x) =
      Fintype.card (J → X) * (Fintype.card J * A.card) := by
  simp only [visits,Finset.card_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  have h (j : J) := average_at j (fun (_ : J → X) a => if a ∈ A then (1:ℕ) else 0)
    (fun _ _ => rfl)
  simp only [smul_eq_mul] at h
  simp only [h]
  simp [mul_left_comm]

lemma partition_count (p : J → Prop) [DecidablePred p] :
    (univ.filter p).card + (univ.filter fun j => ¬ p j).card = Fintype.card J := by
  rw [card_filter,card_filter,← sum_add_distrib]
  have he (j : J) : (if p j then 1 else 0) + (if ¬p j then 1 else 0) = (1:ℕ) := by
    by_cases h : p j <;> simp [h]
  simp only [he,sum_const,card_univ,smul_eq_mul,mul_one]

lemma rare_hits (J : Type) [Fintype J] [DecidableEq J] [Nonempty X] (A : Finset X) {h : ℕ}
    (hh : 0 < h) (hs : 2 * (Fintype.card J * A.card) ≤ h * Fintype.card X) :
    Fintype.card (J → X) ≤ 2 * (univ.filter fun x : J → X => visits A x < h).card := by
  let B := univ.filter fun x : J → X => ¬visits A x < h
  have hb : B.card * h ≤ ∑ x : J → X, visits A x := by
    calc
      _ = ∑ _x ∈ B, h := by simp
      _ ≤ ∑ x ∈ B, visits A x := Finset.sum_le_sum (fun x hx =>
        le_of_not_gt (Finset.mem_filter.mp hx).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have he : 2 * B.card ≤ Fintype.card (J → X) := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos hh (Fintype.card_pos (α:=X)))
    calc
      _ = 2 * (Fintype.card X * (B.card * h)) := by ring
      _ ≤ 2 * (Fintype.card X * (∑ x : J → X, visits A x)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = Fintype.card (J → X) * (2 * (Fintype.card J * A.card)) := by rw [hits_total]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  have ht := partition_count (fun x : J → X => visits A x < h)
  unfold B at he
  omega

#print axioms rare_hits
end
end Astra
