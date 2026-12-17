import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Separated scales of bounded integer forms and simultaneous rounding.
The vector of real arguments may be fixed after the list of shifts.
-/
namespace ShiftGrid
noncomputable section
open Classical Finset

def base (n B : ℕ) := 2 * (n+1) * B + 1
def cap (n B : ℕ) := base n B ^ n

variable {n B : ℕ}

lemma cap_pos (n B : ℕ) : 0 < cap n B := by
  unfold cap base
  positivity

lemma pigeon_bound (n B : ℕ) :
    (base n B * cap n B)^n < (cap n B + 1)^(n+1) := by
  have hp := cap_pos n B
  rw [mul_pow, pow_succ]
  change cap n B * cap n B ^ n < (cap n B + 1)^n * (cap n B + 1)
  rw [mul_comm (cap n B)]
  exact Nat.mul_lt_mul_of_le_of_lt (by gcongr; omega) (by omega) (by positivity)




lemma bounded_relation (v : Fin (n+1) → Fin n → ℤ)
    (hv : ∀ i j, |v i j| ≤ (B : ℤ)) :
    ∃ c : Fin (n+1) → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ (cap n B : ℤ)) ∧
        ∀ j, ∑ i, c i * v i j = 0 := by
  let D := cap n B
  let S := (↑(n+1) : ℤ) * D * B
  let val (a : Fin (n+1) → Fin (D+1)) (j : Fin n) :=
    ∑ i, (↑(a i).val : ℤ) * v i j
  have ha (a : Fin (n+1) → Fin (D+1)) (i) : (↑(a i).val : ℤ) ≤ D := by
    exact_mod_cast Nat.lt_succ_iff.mp (a i).isLt
  have hb (a : Fin (n+1) → Fin (D+1)) (j) : |val a j| ≤ S := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin (n+1), (D:ℤ) * B := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul (ha a i) (hv i j) (abs_nonneg _) (by positivity)
      _ = S := by simp [S]; ring
  have hn (a) (j) : 0 ≤ val a j + S := by linarith [(abs_le.mp (hb a j)).1]
  have hc (a) (j) : (val a j + S).toNat < base n B * D := by
    rw [Int.toNat_lt (hn a j)]
    have dpos : (0:ℤ) < D := by exact_mod_cast cap_pos n B
    have hh : ((base n B * D : ℕ) : ℤ) = 2*S + D := by
      unfold base S
      push_cast
      ring
    rw [hh]
    linarith [(abs_le.mp (hb a j)).2]
  let f : (Fin (n+1) → Fin (D+1)) → Fin n → Fin (base n B * D) :=
    fun a j => ⟨_,hc a j⟩
  have ni : ¬Function.Injective f := by
    intro inj
    have h := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_pi_const, Fintype.card_fin] at h
    exact not_le_of_gt (pigeon_bound n B) h
  unfold Function.Injective at ni
  push_neg at ni
  obtain ⟨a,b,eq,diff⟩ := ni
  refine ⟨fun i => (↑(a i).val:ℤ) - (b i).val, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    apply diff
    funext i
    have he : (↑(a i).val : ℤ) - (b i).val = 0 := by
      apply Classical.byContradiction
      intro ne
      exact h ⟨i,ne⟩
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp he)
  · intro i
    rw [abs_le]
    have ae := ha a i
    have be := ha b i
    dsimp only
    unfold D at ae be
    omega
  · intro j
    have e : (val a j + S).toNat = (val b j + S).toNat :=
      congrArg Fin.val (congrFun eq j)
    have h := congrArg (fun x : ℕ => (x:ℤ)) e
    simpa only [Int.toNat_of_nonneg (hn a j), Int.toNat_of_nonneg (hn b j),
      add_left_inj, val, sub_mul, sum_sub_distrib, sub_eq_zero] using h


def form (x : Fin n → ℝ) (u : Fin n → ℤ) := ∑ j, (u j : ℝ) * x j
def gap (n B : ℕ) : ℝ := ((n : ℝ)+1) * (cap n B : ℝ)

lemma one_le_gap (n B : ℕ) : 1 ≤ gap n B := by
  have hp : (1:ℝ) ≤ cap n B := by exact_mod_cast cap_pos n B
  exact one_le_mul_of_one_le_of_one_le (by simp) hp

def Far (L a b : ℝ) : Prop := L*a < b ∨ L*b < a

lemma no_separated (x : Fin n → ℝ) (v : Fin (n+1) → Fin n → ℤ)
    (hv : ∀ i j, |v i j| ≤ (B : ℤ))
    (nz : ∀ i, 0 < form x (v i))
    (sep : ∀ i j, i ≠ j → Far (gap n B) (form x (v i)) (form x (v j))) :
    False := by
  obtain ⟨c,hn,hc,rel⟩ := bounded_relation v hv
  let z (i) := (c i : ℝ) * form x (v i)
  have canc : ∑ i, z i = 0 := by
    unfold z form
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul]
    have h : ∑ i, (c i : ℝ) * (v i j : ℝ) = 0 := by
      exact_mod_cast rel j
    rw [h,zero_mul]
  let S := univ.filter (fun i => c i ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun i => form x (v i)) hs
  have ck : c k ≠ 0 := (mem_filter.mp hk).2
  have big : form x (v k) ≤ |z k| := by
    have hck : (1:ℝ) ≤ |(c k:ℝ)| := by exact_mod_cast Int.one_le_abs ck
    unfold z
    rw [abs_mul, abs_of_pos (nz k)]
    exact le_mul_of_one_le_left (nz k).le hck
  have small (i) (hi : i ∈ univ.erase k) :
      ((n:ℝ)+1) * |z i| ≤ form x (v k) := by
    by_cases ci : c i = 0
    · simp [z,ci,(nz k).le]
    have le : form x (v i) ≤ form x (v k) :=
      hmax _ (mem_filter.mpr ⟨mem_univ _,ci⟩)
    have sep' : gap n B * form x (v i) < form x (v k) := by
      rcases sep i k (mem_erase.mp hi).1 with h|h
      · exact h
      · exact False.elim ((not_le_of_gt h)
          (le.trans (le_mul_of_one_le_left (nz k).le (one_le_gap n B))))
    have hb : |(c i:ℝ)| ≤ cap n B := by exact_mod_cast hc i
    unfold z
    rw [abs_mul, abs_of_pos (nz i), ← mul_assoc]
    apply le_trans _ sep'.le
    unfold gap
    gcongr
    exact (nz i).le
  have up : ((n:ℝ)+1) * |z k| ≤ (n:ℝ) * form x (v k) := by
    have e : ∑ i ∈ univ.erase k, z i = -z k := by
      apply eq_neg_of_add_eq_zero_left
      rw [sum_erase_add _ _ (mem_univ _)]
      exact canc
    have hle := abs_sum_le_sum_abs z (univ.erase k)
    rw [e,abs_neg] at hle
    apply (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (n:ℝ)+1)).trans
    rw [mul_sum]
    apply (sum_le_sum small).trans
    simp [card_erase_of_mem]
  nlinarith [nz k, mul_le_mul_of_nonneg_left big
    (by positivity : 0 ≤ (n : ℝ)+1)]


def Cover (L a b : ℝ) : Prop := a ≤ L*b ∧ b ≤ L*a

theorem scale_cover (x : Fin n → ℝ) (S : Finset (Fin n → ℤ))
    (hv : ∀ i ∈ S, ∀ j, |i j| ≤ (B : ℤ))
    (nz : ∀ i ∈ S, 0 < form x i) :
    ∃ T ⊆ S, T.card ≤ n ∧ ∀ i ∈ S, ∃ j ∈ T, Cover (gap n B) (form x i) (form x j) := by
  classical
  let L := gap n B
  let sep (T : Finset (Fin n → ℤ)) :=
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Far L (form x a) (form x b)
  let A := S.powerset.filter sep
  have hA : A.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S),by simp [sep]⟩⟩
  obtain ⟨T,ht,hmax⟩ := A.exists_max_image Finset.card hA
  have sub : T ⊆ S := mem_powerset.mp (mem_filter.mp ht).1
  have far : sep T := (mem_filter.mp ht).2
  refine ⟨T,sub,?_,?_⟩
  · by_contra h
    obtain ⟨U,hu,hcard⟩ := exists_subset_card_eq
      (show n+1 ≤ T.card from by omega)
    let e : Fin (n+1) ≃ {a // a ∈ U} := (finCongr hcard.symm).trans U.equivFin.symm
    let v (i) := (e i).val
    have mem (i) : v i ∈ T := hu (e i).property
    apply no_separated (B:=B) x v (fun i => hv _ (sub (mem i))) (fun i => nz _ (sub (mem i)))
    intro i j ne
    apply far _ (mem i) _ (mem j)
    exact fun eq => ne (e.injective (Subtype.ext eq))
  · intro a ha
    by_cases at' : a ∈ T
    · have h := le_mul_of_one_le_left (nz a ha).le (one_le_gap n B)
      exact ⟨a,at',h,h⟩
    by_contra hn
    have top (b) (hb : b ∈ T) : Far L (form x a) (form x b) := by
      by_cases h : L*form x a < form x b
      · exact Or.inl h
      by_cases h' : L*form x b < form x a
      · exact Or.inr h'
      exact False.elim (hn ⟨b,hb,le_of_not_gt h',le_of_not_gt h⟩)
    have hmem : insert a T ∈ A := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset ha sub),?_⟩
      intro i hi j hj ne
      rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
      · exact False.elim (ne (hi.trans hj.symm))
      · subst i
        exact top _ hj
      · subst j
        exact Or.symm (top _ hi)
      · exact far _ hi _ hj ne
    have le := hmax _ hmem
    simp [at'] at le


def Near (ρ a b : ℝ) : Prop := ρ*b ≤ 2*a ∧ a ≤ 2*ρ*b

lemma ratio_bound {L x y a b c d ρ σ : ℝ} (hL : 0 ≤ L)
    (hs : 0 < σ) (hb : 0 < b)
    (ha : Cover L a x) (hb' : Cover L b y) (hc : Cover L c x)
    (hd : Cover L d y) (u : Near ρ a b) (v : Near σ c d) :
    ρ ≤ 4 * L^4 * σ := by
  apply le_of_mul_le_mul_right _ hb
  calc
    _ ≤ 2*a := u.1
    _ ≤ 2*(L*x) := mul_le_mul_of_nonneg_left ha.1 (by norm_num)
    _ ≤ 2*(L*(L*c)) := by gcongr; exact hc.2
    _ ≤ 2*(L*(L*(2*σ*d))) := by gcongr; exact v.2
    _ ≤ 2*(L*(L*(2*σ*(L*y)))) := by gcongr; exact hd.1
    _ ≤ 2*(L*(L*(2*σ*(L*(L*b))))) := by gcongr; exact hb'.2
    _ = _ := by ring

/-- A comparison can be arbitrarily adaptive. Each ambiguous shift
only needs some witness pair of bounded integer forms. -/
theorem simultaneous (x : Fin n → ℝ) (bad : Finset ℝ)
    (sep : ∀ a ∈ bad, ∀ b ∈ bad, a ≠ b → Far (4 * (gap n B)^4) a b)
    (cert : ∀ r ∈ bad, 0 < r ∧ ∃ u v : Fin n → ℤ,
        (∀ i, |u i| ≤ (B:ℤ)) ∧ (∀ i, |v i| ≤ (B:ℤ)) ∧
        0 < form x u ∧ 0 < form x v ∧ Near r (form x u) (form x v)) :
    bad.card ≤ n*n := by
  classical
  have hc : ∀ r : {r // r ∈ bad}, ∃ u v : Fin n → ℤ,
        (∀ i, |u i| ≤ (B:ℤ)) ∧ (∀ i, |v i| ≤ (B:ℤ)) ∧
        0 < form x u ∧ 0 < form x v ∧ Near r.val (form x u) (form x v) :=
    fun r => (cert r.val r.property).2
  choose f g h using hc
  let S := univ.image f ∪ univ.image g
  have hf r : f r ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hg r : g r ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have both (v) (hv : v ∈ S) : (∀ i, |v i| ≤ (B:ℤ)) ∧ 0 < form x v := by
    rcases mem_union.mp hv with u|u <;> obtain ⟨i,_,rfl⟩ := mem_image.mp u
    · exact ⟨(h i).1,(h i).2.2.1⟩
    · exact ⟨(h i).2.1,(h i).2.2.2.1⟩
  obtain ⟨T,_,small,cov⟩ := scale_cover (B:=B) x S
    (fun v hv => (both v hv).1) (fun v hv => (both v hv).2)
  have pick (i : {r // r ∈ bad}) :
      ∃ p : {v // v ∈ T} × {v // v ∈ T},
        Cover (gap n B) (form x (f i)) (form x p.1.val) ∧
        Cover (gap n B) (form x (g i)) (form x p.2.val) := by
    obtain ⟨u,hu,cu⟩ := cov _ (hf i)
    obtain ⟨v,hv,cv⟩ := cov _ (hg i)
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),cu,cv⟩
  choose p hp using pick
  have le (i j) (e : p i = p j) : i.val ≤ 4 * (gap n B)^4 * j.val := by
    have hh := hp j
    rw [← e] at hh
    exact ratio_bound (le_trans zero_le_one (one_le_gap n B))
      (cert _ j.property).1 (h i).2.2.2.1
      (hp i).1 (hp i).2 hh.1 hh.2 (h i).2.2.2.2 (h j).2.2.2.2
  have inj : Function.Injective p := by
    intro i j e
    apply Subtype.ext
    by_contra ne
    rcases sep _ i.property _ j.property ne with u|u
    · exact not_le_of_gt u (le j i e.symm)
    · exact not_le_of_gt u (le i j e)
  have N := Fintype.card_le_of_injective p inj
  simp only [Fintype.card_prod, Fintype.card_coe] at N
  exact N.trans (Nat.mul_le_mul small small)

#print axioms bounded_relation
#print axioms scale_cover
#print axioms simultaneous
end
end ShiftGrid


namespace WitnessLaw

open Finset

/-- p,q are laws conditioned on the retained face, extended by zero.
a,b are the two retained masses, and r,s are the discarded subprobabilities.
The ratio hypotheses are cross-multiplied so that zero entries are allowed. -/
theorem tv_transfer {ι : Type*} (F : Finset ι) (p q r s : ι → ℝ)
    {a b e : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (he : 0 ≤ e)
    (nonneg : ∀ i ∈ F, 0 ≤ p i ∧ 0 ≤ q i ∧ 0 ≤ r i ∧ 0 ≤ s i)
    (close : ∀ i ∈ F, p i ≤ (1+e)*q i ∧ q i ≤ (1+e)*p i)
    (hp : ∑ i ∈ F, p i = 1) (hq : ∑ i ∈ F, q i = 1)
    (hr : ∑ i ∈ F, r i = 1-a) (hs : ∑ i ∈ F, s i = 1-b) :
    (∑ i ∈ F, |(a*p i + r i) - (b*q i + s i)|) / 2 ≤ (1-a)+(1-b)+e := by
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc
    _ ≤ ∑ i ∈ F, ((1-a)*p i + r i + (1-b)*q i + s i + e*(p i + q i)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨p0,q0,r0,s0⟩ := nonneg i hi
      obtain ⟨pq,qp⟩ := close i hi
      have ap := mul_nonneg (sub_nonneg.mpr ha) p0
      have bq := mul_nonneg (sub_nonneg.mpr hb) q0
      have ep := mul_nonneg he p0
      have eq := mul_nonneg he q0
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, hp, hq, hr, hs]
      ring

#print axioms tv_transfer
end WitnessLaw
