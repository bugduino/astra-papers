import Selectors
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option maxHeartbeats 600000
variable {α : Type} {Γ : Ctx α} {a b d n t k r : α → ℕ}

lemma residue_inv (p z : ℕ) (hp : p.Prime) (hz : (z : ZMod p) ≠ 0) :
    Nat.findGreatest (fun j => j < p ∧ (j*z)%p = 1%p) p =
      ((z : ZMod p)⁻¹).val := by
  letI : Fact p.Prime := ⟨hp⟩
  have he (j) : j*z % p = 1%p ↔ (j : ZMod p) * (z : ZMod p) = 1 := by
    rw [←ZMod.natCast_eq_natCast_iff',Nat.cast_mul,Nat.cast_one]
  rw [Nat.findGreatest_eq_iff]
  have lt := ZMod.val_lt ((z : ZMod p)⁻¹)
  refine ⟨lt.le,fun _ => ⟨lt,(he _).mpr ?_⟩,?_⟩
  · rw [ZMod.natCast_zmod_val,inv_mul_cancel₀ hz]
  · intro j hj _ hv
    have e := inv_eq_of_mul_eq_one_left ((he j).mp hv.2)
    have h := congrArg ZMod.val e
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hv.1] at h
    exact hj.ne h

lemma fastInv (u : Fast Γ b) (v : Fast Γ a) (s : Small Γ b)
    (hp : ∀ x, (b x).Prime) (hz : ∀ x, (a x : ZMod (b x)) ≠ 0) :
    Fast Γ (fun x => ((a x : ZMod (b x))⁻¹).val) := by
  have m := Fast.counter s
  have p := u.lift b
  have q := u.search s (fun x j => j < b x ∧ (j*a x)%b x = 1%b x)
    ((m.lt p).and (((m.mul (v.lift b)).mod p).eq ((Fast.num 1).mod p)))
  exact q.congr fun x => residue_inv _ _ (hp x) (hz x)

lemma values (v : Fast Γ b) (s : Small Γ b) (hp : ∀ x, (b x).Prime)
    (u : Fast Γ n) (hn : ∀ x, (n x : ZMod (b x)) ≠ 0)
    (j : Fast Γ a) (h : Small Γ a) :
    Fast Γ (fun x => (((n x : ZMod (b x)) ^ (a x).choose 2)⁻¹).val) ∧
    Fast Γ (fun x => ((n x : ZMod (b x)) ^ (a x).choose 2).val) := by
  have q : Fast Γ (fun x => (a x).choose 2) :=
    ((j.mul (j.sub (.num 1))).div (.num 2)).congr fun x => (Nat.choose_two_right _).symm
  have sq : Small Γ (fun x => (a x).choose 2) := (h.pow 2).mono fun _ => Nat.choose_le_pow ..
  have y := u.power q sq
  have hx (x) : ((n x ^ (a x).choose 2 : ℕ) : ZMod (b x)) ≠ 0 := by
    letI : Fact (b x).Prime := ⟨hp x⟩
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (hn x)
  constructor
  · apply (fastInv v y s hp hx).congr
    intro x; rw [Nat.cast_pow]
  · apply (y.mod v).congr
    intro x; rw [← Nat.cast_pow, ZMod.val_natCast]

attribute [local irreducible] Astra.Finite.prime Astra.Finite.root

lemma getRoot (u : Fast Γ b) (v : Small Γ b) (hp : ∀ x, (b x).Prime)
    (j : Fast Γ a) (h : Small Γ a) :
    Fast Γ (fun x => ((((root (hp x) : ZMod (b x)) ^ (a x).choose 2)⁻¹).val)) ∧
    Fast Γ (fun x => ((root (hp x) : ZMod (b x)) ^ (a x).choose 2).val) :=
  values u v hp (fieldRoot u v hp) (fun x => (root_spec (hp x)).2.1) j h
lemma openLines (u : Fast Γ b) (v : Small Γ b) (ht : ∀ x, 0 < b x)
    (j : Fast Γ a) (h : Small Γ a) :
    let p x := prime (ht x)
    let hp : ∀ x, (p x).Prime := fun x => (prime_spec (ht x)).1
    Fast Γ (fun x => (((root (hp x) : ZMod (p x)) ^ (a x).choose 2)⁻¹).val) ∧
    Fast Γ (fun x => ((root (hp x) : ZMod (p x)) ^ (a x).choose 2).val) := by
  intro p hp
  have sp : Small Γ p := ((Small.num 2).mul (v.pow 100)).mono
    fun x => (prime_spec (ht x)).2.2
  exact getRoot (fieldPrime u v ht) sp hp j h
lemma c_eq {k t r : ℕ} (hk : 0 < k) (ht : 0 < t) (hb : r ≤ t)
    (hkt : k ≤ t) (h17 : 17 ≤ t) (i : Fin (r*(2*k)+t)) :
    ((orderedLines hk ht hb hkt h17).c i).val =
    (((root (prime_spec ht).1 : ZMod (prime ht)) ^ i.val.choose 2)⁻¹).val := rfl
lemma d_eq {k t r : ℕ} (hk : 0 < k) (ht : 0 < t) (hb : r ≤ t)
    (hkt : k ≤ t) (h17 : 17 ≤ t) (i : Fin (r*(2*k)+t)) :
    ((orderedLines hk ht hb hkt h17).d i).val =
    ((root (prime_spec ht).1 : ZMod (prime ht)) ^ i.val.choose 2).val := rfl
#print axioms openLines
#print axioms c_eq
#print axioms d_eq
end
end PriceTime
