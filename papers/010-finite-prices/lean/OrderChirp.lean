import Radices
namespace Astra.Finite
noncomputable section
open Classical Finset Module Submodule
variable {k t b p : ℕ}

def separates (z : ZMod p) :=
  z ≠ 0 ∧ ∀ i j : Fin (p-1), z^i.val = z^j.val → i.val = j.val
lemma primitive (hp : p.Prime) : ∃ a : ℕ, a < p ∧ separates (p:=p) a := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  let z : ZMod p := u
  have hz : z ≠ 0 := u.ne_zero
  have ho : orderOf z = p-1 := by
    rw [show z = (u : ZMod p) from rfl,orderOf_units,hu,Nat.card_eq_fintype_card,
      Fintype.card_units,ZMod.card]
  refine ⟨z.val,ZMod.val_lt _,?_⟩
  rw [ZMod.natCast_zmod_val]
  refine ⟨hz,fun i j he => ?_⟩
  exact pow_injOn_Iio_orderOf (by rw [ho]; exact i.isLt) (by rw [ho]; exact j.isLt) he

def root (hp : p.Prime) : ℕ := Nat.find (primitive hp)
lemma root_spec (hp : p.Prime) : root hp < p ∧ separates (p:=p) (root hp) :=
  Nat.find_spec (primitive hp)

lemma ranked (hp : p.Prime) (hk : 0 < k) (ht : t < p) (hb : b*(2*k) < p)
    (z : ZMod p) (sep : separates z) :
    let c := fun i : ℕ => ((z^(i.choose 2))⁻¹).val
    let d := fun i : ℕ => (z^(i.choose 2)).val
    RankSum ℝ (chirpArray k t b c d) k (b*k-t) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hz,hz'⟩ := sep
  intro c d
  suffices RankSum ℝ (chirpArray k t b c d) k (Fintype.card (Fin b)*k-t) by simpa using this
  apply integer_folded_rank _ hp hk (start k)
  intro E _ _
  let f := ZMod.castHom (dvd_refl p) E
  have hi : Function.Injective f := ZMod.castHom_injective E
  have unique : ∀ i j : ℕ, i < p-1 → j < p-1 → f z ^ i = f z ^ j → i = j := by
    intro i j hi' hj' he
    have he := hi (by rw [map_pow,map_pow]; exact he : f (z^i) = f (z^j))
    exact hz' ⟨i,hi'⟩ ⟨j,hj'⟩ he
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

lemma bertrand (ht : 0 < t) : ∃ p, p.Prime ∧ t^100 < p ∧ p ≤ 2*t^100 :=
  Nat.exists_prime_lt_and_le_two_mul (t^100) (pow_ne_zero _ ht.ne')
def prime (ht : 0 < t) := Nat.find (bertrand ht)
lemma prime_spec (ht : 0 < t) : (prime ht).Prime ∧ t^100 < prime ht ∧ prime ht ≤ 2*t^100 :=
  Nat.find_spec (bertrand ht)

structure LinesAt (k t b : ℕ) where
  c : Astra.Line k t b
  d : Astra.Line k t b
  ok : Lines c d

def orderedLines (hk : 0 < k) (ht : 0 < t) (hb : b ≤ t) (hkt : k ≤ t)
    (h17 : 17 ≤ t) : LinesAt k t b := by
  have hpow : b*(2*k) ≤ t^100 := by
    have hh : b*(2*k) ≤ t^3 := by
      nlinarith [Nat.mul_le_mul hb hkt, Nat.mul_le_mul_right (t*t) (by omega : 2 ≤ t)]
    exact hh.trans (Nat.pow_le_pow_right ht (by decide))
  let p := prime ht
  have h := prime_spec ht
  letI : Fact p.Prime := ⟨h.1⟩
  let z : ZMod p := root h.1
  let c := fun i : ℕ => ((z^(i.choose 2))⁻¹).val
  let d := fun i : ℕ => (z^(i.choose 2)).val
  have hc (i) : c i < 2*t^100 := (ZMod.val_lt _).trans_le h.2.2
  have hd (i) : d i < 2*t^100 := (ZMod.val_lt _).trans_le h.2.2
  have hA := ranked h.1 hk ((Nat.le_self_pow (by decide : 100 ≠ 0) t).trans_lt h.2.1)
    (hpow.trans_lt h.2.1) z (root_spec h.1).2
  let c' : Astra.Line k t b := fun i => ⟨c i.val,hc i.val⟩
  let d' : Astra.Line k t b := fun i => ⟨d i.val,hd i.val⟩
  have hh : chirpArray k t b (readLine c') (readLine d') = chirpArray k t b c d := by
    funext l i j
    have hi := start_full l i
    simp only [chirpArray,readLine,dif_pos (show start k l+i.val < b*(2*k)+t by omega),
      dif_pos (show start k l+i.val+j.val < b*(2*k)+t by omega),
      dif_pos (show j.val < b*(2*k)+t by omega),c',d']
  exact ⟨c',d',by unfold Lines; rw [hh]; exact hA⟩

#print axioms orderedLines
end
end Astra.Finite
