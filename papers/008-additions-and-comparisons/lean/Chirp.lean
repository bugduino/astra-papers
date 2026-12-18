import Condenser
import Mathlib.NumberTheory.Bertrand
namespace Astra
noncomputable section
open Classical Finset Module Submodule
variable {k t b p : ℕ}

lemma choose2_add (i j : ℕ) :
    (i+j).choose 2 = i.choose 2 + j.choose 2 + i*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ' (i+j) 1, Nat.choose_succ_succ' j 1]
    simp [ih, Nat.mul_succ]
    omega

lemma chirp_identity {K : Type} [Field K] {z : K} (hz : z ≠ 0) (i j : ℕ) :
    (z^(i.choose 2))⁻¹ * z^((i+j).choose 2) * (z^(j.choose 2))⁻¹ = z^(i*j) := by
  rw [choose2_add,pow_add,pow_add]
  calc
    _ = ((z^(i.choose 2))⁻¹ * z^(i.choose 2)) *
        ((z^(j.choose 2))⁻¹ * z^(j.choose 2)) * z^(i*j) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hz),inv_mul_cancel₀ (pow_ne_zero _ hz),
      one_mul,one_mul]

def start (k : ℕ) (l : Fin b) : ℕ := l.val * (2*k)
def chirpArray (k t b : ℕ) (c d : ℕ → ℕ) (l : Fin b) (i : Fin (2*k)) (j : Fin t) : ℤ :=
  (c (start k l + i.val) : ℤ) * d (start k l + i.val + j.val) * c j.val

lemma start_bound (l : Fin b) (i : Fin k) : start k l + i.val < b*(2*k) := by
  have hh := Nat.mul_le_mul_right (2*k) l.isLt
  rw [Nat.succ_mul] at hh
  unfold start
  omega

lemma start_inj : Function.Injective (fun a : Fin b × Fin k => start k a.1 + a.2.val) := by
  have sep (l l' : Fin b) (i i' : Fin k) (h : l < l') :
      start k l + i.val < start k l' + i'.val := by
    have hh := Nat.mul_le_mul_right (2*k) (show l.val + 1 ≤ l'.val from h)
    rw [Nat.succ_mul] at hh
    unfold start
    omega
  rintro ⟨l,i⟩ ⟨l',i'⟩ he
  change start k l + i.val = start k l' + i'.val at he
  rcases lt_trichotomy l l' with h|h|h
  · exact False.elim ((sep _ _ i i' h).ne he)
  · subst l'
    have hh : i = i' := Fin.ext (Nat.add_left_cancel he)
    rw [hh]
  · exact False.elim ((sep _ _ i' i h).ne he.symm)

lemma chirp_prime (hp : p.Prime) (hk : 0 < k) (ht : t < p) (hb : b*(2*k) < p) :
    ∃ c d : ℕ → ℕ, (∀ i, c i < p) ∧ (∀ i, d i < p) ∧
      RankSum ℝ (chirpArray k t b c d) k (b*k-t) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  let z : ZMod p := u
  have hz : z ≠ 0 := u.ne_zero
  have ho : orderOf z = p-1 := by
    rw [show z = (u : ZMod p) from rfl,orderOf_units,hu,Nat.card_eq_fintype_card,
      Fintype.card_units,ZMod.card]
  let c (i : ℕ) := ((z^(i.choose 2))⁻¹).val
  let d (i : ℕ) := (z^(i.choose 2)).val
  refine ⟨c,d,fun i => ZMod.val_lt _,fun i => ZMod.val_lt _,?_⟩
  suffices RankSum ℝ (chirpArray k t b c d) k (Fintype.card (Fin b)*k-t) by simpa using this
  apply integer_folded_rank _ hp hk (start k)
  intro E _ _
  let f := ZMod.castHom (dvd_refl p) E
  have hi : Function.Injective f := ZMod.castHom_injective E
  have unique : ∀ i j : ℕ, i < p-1 → j < p-1 → f z ^ i = f z ^ j → i = j := by
    intro i j hi' hj' he
    rw [← map_pow,← map_pow] at he
    rw [← ho] at hi' hj'
    exact pow_injOn_Iio_orderOf hi' hj' (hi he)
  refine ⟨f z,?_,?_,?_⟩
  · intro i j he
    exact Fin.ext (unique _ _ (by omega) (by omega) he)
  · intro x y he
    exact start_inj (unique (start k x.1 + x.2.val) (start k y.1 + y.2.val) (by have := start_bound x.1 x.2; omega)
      (by have := start_bound y.1 y.2; omega) he)
  · intro l
    apply LinearMap.ext
    intro x
    ext i
    change (∑ j, (chirpArray _ _ _ _ _ l i j : E) * x j) = _
    simp only [foldBlock,LinearMap.coe_mk,AddHom.coe_mk]
    apply sum_congr rfl
    intro j _
    congr 1
    have he := congrArg f (chirp_identity hz (start k l + i.val) j.val)
    have cast (x : ZMod p) : (x.val : E) = f x := by rw [← map_natCast f,ZMod.natCast_zmod_val]
    simp only [chirpArray,c,d,Int.cast_mul,Int.cast_natCast,cast]
    simpa only [map_mul,map_pow] using he

theorem short_chirp (hk : 0 < k) (ht : 0 < t) (h : b*(2*k) ≤ t^100) :
    ∃ c d : ℕ → ℕ, (∀ i, c i < 2*t^100) ∧ (∀ i, d i < 2*t^100) ∧
      RankSum ℝ (chirpArray k t b c d) k (b*k-t) := by
  obtain ⟨p,hp,hgt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (t^100) (pow_ne_zero _ ht.ne')
  obtain ⟨c,d,hc,hd,hr⟩ := chirp_prime hp hk
    ((Nat.le_self_pow (by decide : 100 ≠ 0) t).trans_lt hgt) (h.trans_lt hgt)
  exact ⟨c,d,fun i => (hc i).trans_le hle,fun i => (hd i).trans_le hle,hr⟩

#print axioms short_chirp
end
end Astra
