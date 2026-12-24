import ProductReference
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R : Type} [Fintype R] [DecidableEq R] {r : ℕ}

def hasReference (R : Type) [Fintype R] (r q : ℕ) :=
  ∃ (K : Type) (fi : Fintype K) (g : AddCommGroup K),
    letI := fi
    letI := g
    Fintype.card K = q ∧ Nonempty (LinearHalf R K r)

omit [DecidableEq R] in
theorem hasReference.mul {p q : ℕ} (a : hasReference R r p) (b : hasReference R r q) :
    hasReference R r (p*q) := by
  obtain ⟨K,fk,gk,hk,⟨M⟩⟩ := a
  obtain ⟨L,fl,gl,hl,⟨N⟩⟩ := b
  refine ⟨K × L,inferInstance,inferInstance,?_,⟨M.combine N⟩⟩
  rw [Fintype.card_prod,hk,hl]

omit [DecidableEq R] in
theorem ref_one (h : Fintype.card R = 2*r) : hasReference R r 1 := by
  let M : LinearHalf R PUnit r :=
    { size := h, words := univ, zero := mem_univ _, sub := fun _ _ => mem_univ _
      half := by
        intro S _
        exact ⟨fun _ _ _ => Subsingleton.elim _ _,
          fun _ => ⟨⟨fun _ => PUnit.unit,mem_univ _⟩,Subsingleton.elim _ _⟩⟩ }
  exact ⟨PUnit,inferInstance,inferInstance,Fintype.card_unique,⟨M⟩⟩

theorem ref_prime (h : Fintype.card R = 2*r) {p n : ℕ} (hp : Nat.Prime p)
    (hn : 0 < n) (size : Fintype.card R ≤ n) : hasReference R r (p^n) := by
  letI : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p n
  letI : Fintype K := Fintype.ofFinite _
  have E : Fintype.card K = p^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn.ne'
  have C : Fintype.card R ≤ Fintype.card K := by
    rw [E]
    exact size.trans ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hp.two_le n))
  let e := ((Fintype.equivFin R).toEmbedding.trans (Fin.castLEEmb C)).trans
    (Fintype.equivFin K).symm.toEmbedding
  exact ⟨K,inferInstance,inferInstance,E,⟨additiveReference e h⟩⟩

theorem ref_any (h : Fintype.card R = 2*r) {n : ℕ} (hn : 0 < n)
    (size : Fintype.card R ≤ n) (q : ℕ) : 0 < q → hasReference R r (q^n) := by
  induction q using Nat.recOnMul with
  | h0 => simp
  | h1 => simpa using ref_one h
  | hp p hp => exact fun _ => ref_prime h hp hn size
  | h a b ha hb =>
    intro hq
    rw [mul_pow]
    exact (ha (Nat.pos_of_mul_pos_right hq)).mul (hb (Nat.pos_of_mul_pos_left hq))

theorem grouped_reference {A : Type} [Fintype A] [Nonempty A] (h : Fintype.card R = 2*r)
    {n : ℕ} (hn : 0 < n) (size : Fintype.card R ≤ n) :
    ∃ g : AddCommGroup (Fin n → A), letI := g; Nonempty (LinearHalf R (Fin n → A) r) := by
  obtain ⟨K,fi,ga,hc,⟨M⟩⟩ := ref_any h hn size (Fintype.card A) Fintype.card_pos
  let e : (Fin n → A) ≃ K := Fintype.equivOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,hc])
  letI : AddCommGroup (Fin n → A) := e.addCommGroup
  exact ⟨e.addCommGroup,⟨M.reletter (Equiv.addEquiv e)⟩⟩
end Candidate
