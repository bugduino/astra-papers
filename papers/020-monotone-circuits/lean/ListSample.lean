import Lists
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Ring.Pow

/-! Counting random lists. We pay two powers of k per test size
instead of summing a geometric series. All sample counts are integers. -/
namespace Comparison.Lists
open Finset
variable {k c d t b : ℕ}

theorem scaled_union {ι α : Type} [DecidableEq α] (s : Finset ι) (f : ι → Finset α)
    (a n B : ℕ) (hs : s.card ≤ n) (hf : ∀ i ∈ s, a * n * (f i).card ≤ B) :
    a * (s.biUnion f).card ≤ B := by
  by_cases h : s.Nonempty
  · obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => (f i).card) h
    have hc := s.card_biUnion_le_card_mul f _ hmax
    apply le_trans (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hs)))
    rw [← mul_assoc]
    exact hf _ hi
  · simp [not_nonempty_iff_eq_empty.mp h]

def draws (d k : ℕ) := d * (Nat.clog 2 k * (d+3))

theorem shrink {u : ℕ} (hd : 0 < d) (hu : (d+1)*u ≤ d*c) :
    2*u^d ≤ c^d := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hh : (2:ℝ) ≤ (1+(d:ℝ)⁻¹)^d := by
    have hi := one_add_mul_le_pow (a := (d:ℝ)⁻¹) (by linarith [inv_pos.mpr hp]) d
    rwa [mul_inv_cancel₀ hp.ne',one_add_one_eq_two] at hi
  have hh' : (1+(d:ℝ)⁻¹)*u ≤ c := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc, mul_add, mul_one, mul_inv_cancel₀ hp.ne']
    exact_mod_cast hu
  have hi := pow_le_pow_left₀ (by positivity) hh' d
  rw [mul_pow] at hi
  exact_mod_cast (mul_le_mul_of_nonneg_right hh (show 0 ≤ (u:ℝ)^d by positivity)).trans hi

theorem many_draws {u : ℕ} (hd : 0 < d) (hu : (d+1)*u ≤ d*c) :
    k^(d+3) * u^(draws d k) ≤ c^(draws d k) := by
  calc
    _ ≤ (2^(Nat.clog 2 k))^(d+3) * u^(draws d k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) k) _)
    _ = (2*u^d)^(Nat.clog 2 k * (d+3)) := by
      rw [mul_pow,← pow_mul,← pow_mul]; rfl
    _ ≤ _ := by
      unfold draws
      rw [pow_mul c]
      exact Nat.pow_le_pow_left (shrink hd hu) _

def options (b : ℕ) (T : Finset (Fin c)) : Finset (Fin b → Fin c) :=
  Fintype.piFinset fun _ => T

def fail (b : ℕ) (U : Finset (Fin k)) (T : Finset (Fin c)) :
    Finset (Fin k → Fin b → Fin c) :=
  Fintype.piFinset fun i => if i ∈ U then options b T else univ

theorem fail_iff {U : Finset (Fin k)} {T : Finset (Fin c)} {L : Fin k → Fin b → Fin c} :
    L ∈ fail b U T ↔ nb L U ⊆ T := by
  simp only [fail,Fintype.mem_piFinset]
  constructor
  · intro h a ha
    obtain ⟨i,hi,b,rfl⟩ := mem_nb.mp ha
    have ht := h i
    rw [if_pos hi] at ht
    exact Fintype.mem_piFinset.mp ht b
  · intro h i
    split_ifs with hi
    · exact Fintype.mem_piFinset.mpr fun b => h (mem_nb.mpr ⟨i,hi,b,rfl⟩)
    · exact mem_univ _

theorem card_fail (U : Finset (Fin k)) (T : Finset (Fin c)) :
    (fail b U T).card = (T.card ^ b)^U.card * (c^b)^(k - U.card) := by
  simp only [fail,Fintype.card_piFinset, apply_ite card]
  rw [Finset.prod_ite]
  have e : univ.filter (fun i => i ∉ U) = Uᶜ := by ext; simp
  simp [e,options,Fintype.card_piFinset,Fintype.card_fun,card_compl]

def tests (c d t : ℕ) : Finset (Finset (Fin c)) :=
  (if c ≤ d*t then univ else univ.powersetCard t).filter fun T => (d+1)*T.card ≤ d*c

theorem card_tests (hd : 1 ≤ d) (hc : 2 ≤ c) (hk : c ≤ k) :
    (tests c d t).card ≤ k^(d*t) := by
  unfold tests
  apply (card_filter_le _ _).trans
  split_ifs with h
  · simp only [card_univ,Fintype.card_finset,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (hc.trans hk) _).trans (Nat.pow_le_pow_right (by omega) h)
  · rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hk _)).trans
      (Nat.pow_le_pow_right (by omega) (by simpa using Nat.mul_le_mul_right t hd))

theorem avoid_tests (hd : 1 ≤ d) (hc : 2 ≤ c) (hk : c ≤ k) :
    ∃ L : Fin k → Fin (draws d k) → Fin c,
      ∀ U : Finset (Fin k), 0 < U.card → ∀ T ∈ tests c d U.card, ¬ nb L U ⊆ T := by
  let b := draws d k
  let bad (t : ℕ) (U : Finset (Fin k)) := (tests c d (t+1)).biUnion (fail b U)
  let badSize (t : ℕ) := (univ.powersetCard (t+1)).biUnion (bad t)
  have hk2 : 2 ≤ k := hc.trans hk
  have bound : 2 * ((range k).biUnion badSize).card ≤ (c^b)^k := by
    refine scaled_union _ badSize _ k _ (card_range _).le fun t ht => ?_
    have ht' : t+1 ≤ k := mem_range.mp ht
    refine scaled_union _ (bad t) _ (k^(t+1)) _
      (by rw [card_powersetCard,card_univ,Fintype.card_fin]; exact Nat.choose_le_pow _ _) ?_
    intro U hU
    have hu := (mem_powersetCard.mp hU).2
    refine scaled_union _ (fail b U) _ _ _ (card_tests hd hc hk) ?_
    intro T hT
    have hs := many_draws (k := k) hd (mem_filter.mp hT).2
    have H : 2*k*k^(t+1)*k^(d*(t+1)) ≤ (k^(d+3))^(t+1) := by
      have hh := Nat.mul_le_mul_right (k^(t+1)*k^(d*(t+1))) (Nat.mul_le_mul_right k hk2)
      rw [← pow_two,← pow_add,← pow_add] at hh
      rw [mul_assoc (2*k), ← pow_add, ← pow_mul]
      apply hh.trans
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    rw [card_fail,hu,← mul_assoc]
    have hpow := Nat.pow_le_pow_left hs (t+1)
    rw [mul_pow] at hpow
    apply le_trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ H).trans hpow))
    rw [← pow_add,Nat.add_sub_of_le ht']
  have hh : ((range k).biUnion badSize).card <
      (univ : Finset (Fin k → Fin b → Fin c)).card := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin]
    have hp : 0 < (c^b)^k := Nat.pow_pos (Nat.pow_pos (by omega))
    omega
  obtain ⟨L,_,hL⟩ := not_subset.mp (show ¬ univ ⊆ (range k).biUnion badSize from
    fun h => not_le.mpr hh (card_le_card h))
  refine ⟨L,fun U hU T hT he => hL ?_⟩
  have ht := card_le_univ U
  rw [Fintype.card_fin] at ht
  refine mem_biUnion.mpr ⟨U.card-1,mem_range.mpr (by omega),?_⟩
  unfold badSize bad
  rw [Nat.sub_add_cancel hU]
  exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_biUnion.mpr ⟨T,hT,fail_iff.mpr he⟩⟩

theorem random_expand {r s : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) (hk : c ≤ k)
    (hr : 0 < r) (ha : r ≤ s+2*r) (hb : c ≤ d*r) (hs : (d+1)*(s+2*r) ≤ d*c) :
    ∃ L : Fin k → Fin (draws d k) → Fin c, Expand L r s := by
  obtain ⟨L,hL⟩ := avoid_tests hd hc hk
  refine ⟨L,hr,?_,?_⟩
  · intro U hu
    by_contra! h
    have hu' := (Nat.mul_le_mul_left (d+1) (hu.trans ha)).trans hs
    have huc : U.card ≤ c := by
      have hh : d*U.card ≤ d*c := (Nat.mul_le_mul_right _ (Nat.le_succ d)).trans hu'
      exact Nat.le_of_mul_le_mul_left hh hd
    obtain ⟨T,hsub,ht,he⟩ := exists_subsuperset_card_eq (subset_univ _) h.le
      (by simpa using huc : U.card ≤ (univ : Finset (Fin c)).card)
    refine hL U (by omega) T (mem_filter.mpr ⟨?_,by rwa [he]⟩) hsub
    split_ifs
    · exact mem_univ _
    · exact mem_powersetCard.mpr ⟨ht,he⟩
  · intro U hu hu'
    by_contra! h
    refine hL U (hr.trans_le hu) (nb L U) (mem_filter.mpr ⟨?_,?_⟩) (Subset.refl _)
    · rw [if_pos (hb.trans (Nat.mul_le_mul_left _ hu))]
      exact mem_univ _
    · exact (Nat.mul_le_mul_left _ (h.trans (Nat.add_le_add_left hu' _))).trans hs

theorem add_two {r s : ℕ} {L : Fin k → Fin b → Fin c} (hc : 2 ≤ c) (ex : Expand L r s) :
    ∃ L' : Fin k → (Fin b ⊕ Bool) → Fin c, Varies L' ∧ Expand L' r s := by
  let a : Fin c := ⟨0,by omega⟩
  let a' : Fin c := ⟨1,by omega⟩
  let L' (i : Fin k) := Sum.elim (L i) (fun u : Bool => if u then a else a')
  have hh (U : Finset (Fin k)) : (nb L U).card ≤ (nb L' U).card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨i,hi,j,hj⟩ := mem_nb.mp hx
    exact mem_nb.mpr ⟨i,hi,Sum.inl j,hj⟩
  refine ⟨L',?_,ex.pos,fun U hu => (ex.small U hu).trans (hh U),
    fun U hu hu' => (ex.large U hu hu').trans_le (hh U)⟩
  intro i x
  by_cases he : a = x
  · exact ⟨Sum.inr false,by rw [← he]; exact fun h => absurd (congrArg Fin.val h) (by decide : 1 ≠ (0:ℕ))⟩
  · exact ⟨Sum.inr true,he⟩

/-- All holes are available. At capacity c the adversary only needs
injectivity on the currently occupied pigeons. -/
theorem full_avoid {p : Finset (Fin k)} {z : Fin k → Fin c}
    (hc : 2 ≤ c) (w : Win (collision (fun _ x => x)) c p z)
    (h : Set.InjOn z p) : False := by
  haveI : Nonempty (Fin c) := ⟨⟨0,by omega⟩⟩
  haveI : Nontrivial (Fin c) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,
    fun e => absurd (congrArg Fin.val e) (by decide : (0:ℕ) ≠ 1)⟩⟩
  induction w with
  | done _ a hvalid => exact no_answer (fun _ x => exists_ne x) h a.1 a.2 hvalid
  | erase _ hq _ ih => exact ih (h.mono hq)
  | @ask p z i hi nxt ih =>
    have hs := (nxt (Classical.arbitrary (Fin c))).size
    rw [card_insert_of_not_mem hi] at hs
    have hh : ¬ univ ⊆ p.image z := by
      intro hn
      have := (card_le_card hn).trans card_image_le
      rw [card_univ,Fintype.card_fin] at this
      omega
    obtain ⟨a,_,ha⟩ := not_subset.mp hh
    apply ih a
    apply card_image_iff.mp
    have he : p.image (Function.update z i a) = p.image z := image_congr fun j hj => by
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [hji]
    rw [image_insert,he,Function.update_self,card_insert_of_not_mem ha,
      card_insert_of_not_mem hi,card_image_iff.mpr h]

/-- For d ≥ 4 the relative loss in width is at most 3/d. The alphabet
has size at most d + 2 + 2d(2d+3)⌈log₂ k⌉. -/
theorem short_lists (hd : 4 ≤ d) (hc : 2 ≤ c) (hk : c < k) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (L : Fin k → B → Fin c),
      2 ≤ Fintype.card B ∧ Fintype.card B ≤ d + 2 + draws (2*d) k ∧
      d * (c+1) ≤ d * width (total L (by simpa using hk)) + 3*c := by
  by_cases h : c < d
  · haveI : Nonempty (Fin c) := ⟨⟨0,by omega⟩⟩
    let L : Fin k → Fin c → Fin c := fun _ x => x
    refine ⟨Fin c,inferInstance,inferInstance,L,by simpa,by simp; omega,?_⟩
    have hh : c < width (total L (by simpa using hk)) := by
      by_contra! hn
      obtain ⟨z,hz⟩ := width_spec (total L (by simpa using hk))
      exact full_avoid hc (hz.weaken hn) (by simp)
    exact le_trans (Nat.mul_le_mul_left d hh) (Nat.le_add_right _ _)
  let r := c/d
  let s := c-3*r
  have hr : 0 < r := Nat.div_pos (by omega) (by omega)
  have hlo : d*r ≤ c := Nat.mul_div_le c d
  have hhi : c < d*(r+1) := Nat.lt_mul_div_succ c (by omega : 0 < d)
  have hh : c ≤ 2*d*r := by nlinarith
  have hs : s+3*r = c := Nat.sub_add_cancel (by nlinarith)
  have hbound : (2*d+1)*(s+2*r) ≤ 2*d*c := by
    calc
      _ = 2*d*c + (s+2*r) - 2*d*r := by rw [← hs]; exact Nat.eq_sub_of_add_eq (by ring)
      _ ≤ _ := Nat.sub_le_iff_le_add.mpr (by omega)
  obtain ⟨L,hex⟩ := random_expand (by omega : 1 ≤ 2*d) hc hk.le hr (by omega) hh hbound
  obtain ⟨L',hv,he⟩ := add_two hc hex
  refine ⟨_,inferInstance,inferInstance,L',?_,?_,?_⟩
  · simp
  · simp; omega
  · have hw := hard hv he (by simpa using hk)
    calc
      _ = d*(s+1) + 3*(d*r) := by rw [← hs]; ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left d hw) (Nat.mul_le_mul_left 3 hlo)

end Comparison.Lists
