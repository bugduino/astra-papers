import PackFour
import ShortTotal
import Marginals
import MatrixField
namespace Astra.Cert.Ternary
noncomputable section
open Classical Finset
variable {k t b a ell g l d : ℕ}

abbrev Packing (l k a d : ℕ) := Pack (Fin l) (Fin (2*k)) (Fin a) d
abbrev Bank (b d t : ℕ) := (Fin b × Address d) → Fin (t^100)

def tap (p : Packing l k a d) (i : Fin l) (j : Fin (2*k) × Fin b × Fin a) :
    Fin b × Address d := (j.2.1,p.slot i (j.1,j.2.2))

lemma tap_inj (p : Packing l k a d) (i : Fin l) : Function.Injective (tap (b:=b) p i) := by
  rintro ⟨j,u,v⟩ ⟨j',u',v'⟩ he
  have hh := p.slot_inj i (congrArg Prod.snd he)
  have hb : u = u' := congrArg (fun z : Fin b × Address d => z.1) he
  simp only [Prod.mk.injEq] at hh ⊢
  exact ⟨hh.1,hb,hh.2⟩

structure Batch (l k t b a d : ℕ) where
  p : Packing l k a d
  c : Line k t b
  e : Line k t b
  H : Bank b d t

def Batch.data (z : Batch l k t b a d) (i : Fin l) : FieldData k t b a :=
  (z.c,z.e,z.H ∘ tap z.p i)

lemma bank_for (p : Packing l k a d)
    {A : Fin b → Fin (2*k) → Fin t → ℤ}
    (ht : 17 ≤ t) (hk : k ≤ t) (hb : 4*t ≤ b*k) (ha : b*a ≤ t)
    (hg : 0 < g) (hg' : 128*g ≤ b*a) (he : 128*ell ≤ b*a*k) (hl : l ≤ t)
    (hA : RankSum ℝ A k (b*k-t)) :
    ∃ H : Bank b d t, ∀ i : Fin l, Astra.Finite.Limit (localChecks A (gridVector (H ∘ tap p i))) g ell k := by
  have hp : 0 < k := Nat.pos_of_mul_pos_left (show 0 < b*k by omega)
  have hq : 0 < 2*k*(b*a) := Nat.mul_pos (by omega) (by omega)
  let F := Astra.Finite.failures (Fin a) A g ell k (t^100)
  have hc : l*F.card < (t^100)^(2*k*(b*a)) := by
    have hi := Astra.Finite.short_count ht hk hb ha hg hg' he hA
    have hn : l < t^(29*(2*k*(b*a))) :=
      hl.trans_lt (by simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < t) (show 1 < 29*(2*k*(b*a)) by omega))
    by_cases hz : 0 < F.card
    · rw [mul_comm]
      exact (Nat.mul_lt_mul_of_pos_left hn hz).trans_le hi
    · rw [Nat.eq_zero_of_not_pos hz,mul_zero]
      positivity
  letI : NeZero (t^100) := ⟨by positivity⟩
  obtain ⟨H,h⟩ := simultaneous (tap (b:=b) p) (tap_inj p) F (by simpa [Fintype.card_fun] using hc)
  refine ⟨H,fun i => ?_⟩
  by_contra hn
  exact h i (mem_filter.mpr ⟨by simp,hn⟩)

theorem good_batch (p : Packing l k a d)
    (ht : 17 ≤ t) (hp : 0 < k) (hk : k ≤ t) (hb : 4*t ≤ b*k) (ha : b*a ≤ t)
    (hg : 0 < g) (hg' : 128*g ≤ b*a) (he : 128*ell ≤ b*a*k) (hl : l ≤ t) :
    ∃ z : Batch l k t b a d, ∀ i, Astra.Finite.Limit (checks (z.data i)) g ell k := by
  have hpos : 0 < b*a := by omega
  have hbt : b ≤ t := (Nat.le_mul_of_pos_right b (Nat.pos_of_mul_pos_left hpos)).trans ha
  have hpow : b*(2*k) ≤ t^100 := by
    have hh : b*(2*k) ≤ t^3 := by
      nlinarith [Nat.mul_le_mul hbt hk, Nat.mul_le_mul_right (t*t) (by omega : 2 ≤ t)]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨c,e,hc,hd,hA⟩ := short_chirp hp (by omega) hpow
  obtain ⟨H,h⟩ := bank_for p ht hk hb ha hg hg' he hl hA
  let c' : Line k t b := fun i => ⟨c i.val,hc i.val⟩
  let e' : Line k t b := fun i => ⟨e i.val,hd i.val⟩
  have hh : chirpArray k t b (readLine c') (readLine e') = chirpArray k t b c e := by
    funext l i j
    have hi := start_full l i
    simp only [chirpArray,readLine,dif_pos (show start k l+i.val < b*(2*k)+t by omega),
      dif_pos (show start k l+i.val+j.val < b*(2*k)+t by omega),
      dif_pos (show j.val < b*(2*k)+t by omega),c',e']
  refine ⟨⟨p,c',e',H⟩,fun i => ?_⟩
  simp only [Batch.data,checks,hh]
  exact h i

#print axioms good_batch
end
end Astra.Cert.Ternary
