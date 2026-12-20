import BankFour
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {k t b a ell g l r : ℕ}

def Lines (c e : Line k t b) :=
  RankSum ℝ (chirpArray k t b (readLine c) (readLine e)) k (b*k-t)

lemma lines_exist (ht : 17 ≤ t) (hp : 0 < k) (hk : k ≤ t) (ha : b*a ≤ t)
    (pa : 0 < a) : ∃ c e : Line k t b, Lines c e := by
  have hbt : b ≤ t := (Nat.le_mul_of_pos_right b pa).trans ha
  have hpow : b*(2*k) ≤ t^100 := by
    have hh : b*(2*k) ≤ t^3 := by
      nlinarith [Nat.mul_le_mul hbt hk, Nat.mul_le_mul_right (t*t) (by omega : 2 ≤ t)]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨c,e,hc,hd,hA⟩ := short_chirp hp (by omega) hpow
  let c' : Line k t b := fun i => ⟨c i.val,hc i.val⟩
  let e' : Line k t b := fun i => ⟨e i.val,hd i.val⟩
  have hh : chirpArray k t b (readLine c') (readLine e') = chirpArray k t b c e := by
    funext l i j
    have hi := start_full l i
    simp only [chirpArray,readLine,dif_pos (show start k l+i.val < b*(2*k)+t by omega),
      dif_pos (show start k l+i.val+j.val < b*(2*k)+t by omega),
      dif_pos (show j.val < b*(2*k)+t by omega),c',e']
  exact ⟨c',e',by unfold Lines; rw [hh]; exact hA⟩

lemma union_marginal {I J X L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype L]
    [Nonempty X] [DecidableEq I] [DecidableEq J]
    (p : L → I → J) (hp : ∀ l, Function.Injective (p l)) (A : Finset (I → X))
    (ha : 2^r * Fintype.card L * A.card ≤ Fintype.card (I → X)) :
    2^r * (univ.filter fun z : J → X => ∃ l, z ∘ p l ∈ A).card ≤ Fintype.card (J → X) := by
  let B (l : L) := univ.filter fun z : J → X => z ∘ p l ∈ A
  let U := univ.biUnion B
  have hu : U.card * Fintype.card (I → X) ≤
      Fintype.card L * (A.card * Fintype.card (J → X)) := by
    refine (Nat.mul_le_mul_right _ (card_biUnion_le (s:=univ) (t:=B))).trans ?_
    rw [sum_mul]
    simpa only [card_univ,smul_eq_mul] using sum_le_card_nsmul univ
      (fun l => (B l).card * Fintype.card (I → X)) _ (fun l _ => marginal _ (hp l) A)
  rw [show (univ.filter fun z : J → X => ∃ l, z ∘ p l ∈ A) = U by ext; simp [U,B]]
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α:=I → X))
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  rw [mul_comm (Fintype.card (J → X))]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ ha)

abbrev Addresses (k b a : ℕ) := Fin (2*k) × Fin b × Fin a
variable {J : Type} [Fintype J] [DecidableEq J]

def byTap (c e : Line k t b) (p : Fin l → Addresses k b a → J)
    (z : J → Fin (t^100)) (i : Fin l) : FieldData k t b a := (c,e,z ∘ p i)

lemma fails_mem {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {A : L → J → I → ℤ} {p : ℕ} {x : J × L × T → Fin p}
    (bad : ¬Limit (localChecks A (gridVector x)) g ell k) :
    x ∈ failures T A g ell k p := mem_filter.mpr ⟨mem_univ _,bad⟩

lemma project_bad {I J X L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype L]
    [Nonempty X] [DecidableEq I] [DecidableEq J]
    (p : L → I → J) (hp : ∀ l, Function.Injective (p l)) (A : Finset (I → X))
    (ha : 2^r * Fintype.card L * A.card ≤ Fintype.card (I → X))
    (test : (J → X) → L → Prop) [DecidablePred (fun z => ¬∀ i, test z i)]
    (imp : ∀ z l, ¬test z l → z ∘ p l ∈ A) :
    2^r * (univ.filter fun z => ¬∀ i, test z i).card ≤ Fintype.card (J → X) := by
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (union_marginal p hp A ha)
  intro z hz
  obtain ⟨i,hi⟩ := not_forall.mp (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,i,imp z i hi⟩

set_option maxHeartbeats 280000 in
theorem random_bank {c e : Line k t b} (lines : Lines c e)
    (p : Fin l → Addresses k b a → J) (hp : ∀ i, Function.Injective (p i))
    (ht : 17 ≤ t) (hk : k ≤ t) (hb : 4*t ≤ b*k) (ha : b*a ≤ t)
    (hg : 0 < g) (hg' : 128*g ≤ b*a) (he : 128*ell ≤ b*a*k)
    (budget : 2^r*l ≤ t^(29*(2*k*(b*a)))) :
    2^r * (univ.filter fun z : J → Fin (t^100) =>
      ¬∀ i, Limit (checks (byTap c e p z i)) g ell k).card ≤ Fintype.card (J → Fin (t^100)) := by
  haveI : Nonempty (Fin (t^100)) := ⟨⟨0,pow_pos (by omega) _⟩⟩
  let A := chirpArray k t b (readLine c) (readLine e)
  let F := failures (Fin a) A g ell k (t^100)
  have hc : 2^r * Fintype.card (Fin l) * F.card ≤ Fintype.card (Addresses k b a → Fin (t^100)) := by
    simp only [Addresses,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [mul_comm _ F.card]
    exact (Nat.mul_le_mul_left _ budget).trans (short_count (A:=A) ht hk hb ha hg hg' he lines)
  exact project_bad p hp F hc (fun z i => Limit (checks (byTap c e p z i)) g ell k)
    fun z i hi => fails_mem (A:=A) (x:=z ∘ p i) hi

#print axioms random_bank
end
end Astra.Finite
