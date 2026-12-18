import Local
namespace Astra
noncomputable section
open Classical Finset Module
variable {t k b a g ell q u : ℕ}

lemma grid_cost (ht : 17 ≤ t) (hq : q ≤ 2*t^2) :
    gridCost q (t^100) ≤ t^105 := by
  let p := t^100
  have hp : 1 ≤ p := Nat.one_le_pow _ _ (by omega)
  have he : q*(q*4)+1 ≤ t^5 := by
    have hh := Nat.mul_le_mul hq (Nat.mul_le_mul_right 4 hq)
    have h1 : 1 ≤ t^4 := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_right (t^4) ht
    nlinarith
  calc
    gridCost q (t^100) ≤ q * (p * (q*4)) + p :=
      Nat.add_le_add (Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) hp
    _ = (q*(q*4)+1) * p := by ring
    _ ≤ t^5 * t^100 := Nat.mul_le_mul_right _ he
    _ = t^105 := (pow_add t 5 100).symm

lemma grid_small (ht : 17 ≤ t) (hq : q ≤ 2*t^2)
    (hg : 2*g ≤ t) (hell : 2*((2*ell)*t) ≤ q) (hu : 3*u ≤ 2*q) :
    (((2*g)^((2*ell)*t) * 2^q) * gridCost q (t^100)^u) * t^(29*q)
      ≤ (t^100)^q := by
  have hc : (2*g)^((2*ell)*t) * 2^q ≤ t^q := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow,← pow_mul,← pow_mul]
    have h1 := (Nat.pow_le_pow_left hg (((2*ell)*t)*2)).trans
      (Nat.pow_le_pow_right (by omega : 0 < t) (by omega : (2*ell*t)*2 ≤ q))
    have h2 : 2^(q*2) ≤ t^q := by
      rw [Nat.mul_comm q 2,pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    rw [pow_two]
    exact Nat.mul_le_mul h1 h2
  calc
    _ ≤ (t^q * (t^105)^u) * t^(29*q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.pow_le_pow_left (grid_cost ht hq) _))
    _ ≤ (t^100)^q := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)

lemma short_count {A : Fin b → Fin (2*k) → Fin t → ℤ}
    (ht : 17 ≤ t) (hk : k ≤ t) (hb : 4*t ≤ b*k) (ha : b*a ≤ t)
    (hg : 0 < g) (hg' : 128*g ≤ b*a) (he : 128*ell*t ≤ b*a*k)
    (hA : RankSum ℝ A k (b*k-t)) :
    (failures (Fin a) A g ell k (t^100)).card * t^(29*(2*k*(b*a))) ≤
      (t^100)^(2*k*(b*a)) := by
  have h := local_count (Fin a) A hA hg ell (t^100) (2*k*(b*a)) (by simp)
  simp only [Fintype.card_fin] at h
  refine (Nat.mul_le_mul_right _ h).trans (grid_small ht ?_ ?_ ?_ ?_)
  · nlinarith [Nat.mul_le_mul hk ha]
  · omega
  · nlinarith
  · have h1 := Nat.mul_le_mul_right k hg'
    have h2 := Nat.mul_le_mul_right a hb
    have hsub : (b*k-t)*a = b*k*a-t*a := Nat.sub_mul _ _ _
    have h3 : t*a ≤ b*k*a := Nat.mul_le_mul_right _ (by omega)
    have h4 : b*k*a ≤ 2*k*(b*a) := by nlinarith
    have h5 : (b*k-t)*a + t*a = b*k*a := by omega
    have h6 : (2*k*(b*a) - (b*k-t)*a) + (b*k-t)*a = 2*k*(b*a) := by omega
    nlinarith

theorem short_matrix (ht : 17 ≤ t) (hp : 0 < k) (hk : k ≤ t) (hb : 4*t ≤ b*k)
    (ha : b*a ≤ t) (hg : 0 < g) (hg' : 128*g ≤ b*a) (he : 128*ell*t ≤ b*a*k) :
    ∃ (c d : ℕ → ℕ) (y : (Fin (2*k) × (Fin b × Fin a)) → Fin (t^100)),
      (∀ i, c i < 2*t^100) ∧ (∀ i, d i < 2*t^100) ∧
      Obstruction (localChecks (chirpArray k t b c d) (gridVector y)) g ell k := by
  have hpos : 0 < b*a := by omega
  have hq : 0 < 2*k*(b*a) := Nat.mul_pos (by omega) hpos
  have hbt : b ≤ t := (Nat.le_mul_of_pos_right b (Nat.pos_of_mul_pos_left hpos)).trans ha
  have hpow : b*(2*k) ≤ t^100 := by
    have hh : b*(2*k) ≤ t^3 := by
      nlinarith [Nat.mul_le_mul hbt hk, Nat.mul_le_mul_right (t*t) (by omega : 2 ≤ t)]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨c,d,hc,hd,hA⟩ := short_chirp hp (by omega) hpow
  let A := chirpArray k t b c d
  let Y := Fin (2*k) × (Fin b × Fin a) → Fin (t^100)
  have hall : (univ : Finset Y).card = (t^100)^(2*k*(b*a)) := by simp [Y,Fintype.card_fun]
  have hi := short_count ht hk hb ha hg hg' he hA
  have hf : failures (Fin a) A g ell k (t^100) ≠ univ := by
    intro heq
    change (failures (Fin a) A g ell k (t^100)).card * _ ≤ _ at hi
    rw [heq,hall] at hi
    have h1 : 1 < t^(29*(2*k*(b*a))) :=
      one_lt_pow₀ (by omega) (by omega)
    have h2 : 0 < (t^100)^(2*k*(b*a)) := pow_pos (pow_pos (by omega) _) _
    exact (not_lt_of_ge hi) (by simpa using Nat.mul_lt_mul_of_pos_left h1 h2)
  have hex : ∃ y : Y, y ∉ failures (Fin a) A g ell k (t^100) := by
    by_contra! h
    exact hf (eq_univ_of_forall h)
  obtain ⟨y,hy⟩ := hex
  exact ⟨c,d,y,hc,hd,by_contra (fun bad => hy (mem_filter.mpr ⟨by simp,bad⟩))⟩

#print axioms short_matrix
end
end Astra
