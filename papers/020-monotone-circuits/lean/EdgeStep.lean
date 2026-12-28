import FragAvoid
import FragProjection
import Mathlib.Algebra.Order.Ring.Pow

/-! One step of the forbidden-edge coupling. Tilting the data law by
the likelihood of an edge sample leaves the unprocessed vertex indicators
independent. Conditions are stated even for zero-mass fibers. -/
noncomputable section
namespace Comparison.Edges
open Finset Frag
open scoped Classical
variable {X V E : Type} [Fintype X] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {p q : ℝ} {μ : X → ℝ} {W : X → Finset V} {A : Finset V} {v : V}

def ProductOn (μ : X → ℝ) (W : X → Finset V) (p : ℝ) (A : Finset V) :=
  ∀ C ⊆ A, mass μ (fun x => C ⊆ W x) = p^C.card

omit [Fintype V] [DecidableEq V] in
lemma ProductOn.total (h : ProductOn μ W p A) : ∑ x, μ x = 1 := by
  simpa [mass] using h ∅ (empty_subset _)

omit [Fintype V] [DecidableEq V] in
lemma ProductOn.mono (h : ProductOn μ W p A) {B} (hs : B ⊆ A) :
    ProductOn μ W p B := fun C hc => h C (hc.trans hs)

def offset (μ : X → ℝ) (W : X → Finset V) (v : V) (p : ℝ) (x : X) :=
  (if v ∈ W x then μ x else 0) - p * μ x

/-- Each fiber of the tail has exactly the initial Bernoulli split. -/
lemma balance (h : ProductOn μ W p (insert v A)) (hv : v ∉ A) :
    push (offset μ W v p) (fun x => W x ∩ A) = fun _ => 0 := by
  apply by_contains
  intro T
  rw [push_event]
  by_cases ht : T ⊆ A
  · have hh := h (insert v T) (insert_subset_insert v ht)
    rw [card_insert_of_not_mem (fun hx => hv (ht hx)),pow_succ',← h T
      (ht.trans (subset_insert _ _))] at hh
    have he : mass (offset μ W v p) (fun x => T ⊆ W x ∩ A) =
        mass μ (fun x => insert v T ⊆ W x) - p * mass μ (fun x => T ⊆ W x) := by
      unfold mass
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hw : T ⊆ W x <;> by_cases he : v ∈ W x <;>
        simp [offset,subset_inter_iff,ht,hw,he,insert_subset_iff]
    rw [he,hh,sub_self]
    simp [mass]
  · simp [mass,subset_inter_iff,ht]

lemma tail_zero (f : Finset V → ℝ) (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (T : Finset V) (ht : T ⊆ A) :
    ∑ x, (if T ⊆ W x then offset μ W v p x * f (W x ∩ A) else 0) = 0 := by
  have hh := push_sum (offset μ W v p) (fun x => W x ∩ A) (fun D => if T ⊆ D then f D else 0)
  rw [balance h hv] at hh
  simpa [subset_inter_iff,ht,mul_ite] using hh.symm

def avoid (q : ℝ) (F Z : Finset E) :=
  if Disjoint Z F then ((1-q)^F.card)⁻¹ else 0

lemma avoid_mean (hq : 0 < q) (hq' : q < 1) (F : Finset E) :
    ∑ Z, ber q Z * avoid q F Z = 1 := by
  have hh := avoid_weight hq F (fun _ => 1)
  simp only [mul_one,ber_sum] at hh
  have hp := sub_pos.mpr hq'
  simp only [avoid,mul_ite,mul_zero,← sum_filter,← sum_mul]
  rw [← sum_filter] at hh
  rw [← hh,mul_inv_cancel₀ (by positivity)]

omit [Fintype E] in
lemma avoid_bound (hp : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (F Z : Finset E) (hh : q*F.card ≤ p) :
    0 ≤ avoid q F Z ∧ avoid q F Z ≤ 1/(1-p) := by
  have ht : 1-p ≤ (1-q)^F.card := by
    have he := one_add_mul_le_pow (a := -q) (by linarith) F.card
    simp only [sub_eq_add_neg]
    linarith
  have hl : 0 < 1-p := by linarith
  unfold avoid
  split
  · exact ⟨by have := hl.trans_le ht; positivity,by rw [← one_div]; exact one_div_le_one_div_of_le hl ht⟩
  · exact ⟨le_rfl,by positivity⟩

variable {F : X → Finset E}

def off (v : V) (W : X → Finset V) (F : X → Finset E) (q : ℝ)
    (x : X) (Z : Finset E) := if v ∈ W x then 0 else avoid q (F x) Z

def fiber (μ : X → ℝ) (W : X → Finset V) (A D : Finset V) : X → ℝ :=
  fun x => if W x ∩ A = D then μ x else 0

def correction (μ : X → ℝ) (W : X → Finset V) (F : X → Finset E)
    (A : Finset V) (v : V) (p q : ℝ) (D : Finset V) (Z : Finset E) :=
  let w := fiber μ W A D
  if (∑ x, w x) = 0 then 1 else
    ((∑ x, w x) - ∑ x, w x * off v W F q x Z) / (p * ∑ x, w x)

omit [Fintype V] [Fintype X] in
lemma fiber_nn (hn : ∀ x, 0 ≤ μ x) (A D : Finset V) (W : X → Finset V) (x : X) :
    0 ≤ fiber μ W A D x := by unfold fiber; split <;> simp [hn]

lemma fiber_split (h : ProductOn μ W p (insert v A)) (hv : v ∉ A) (D : Finset V) :
    ∑ x, (if v ∈ W x then fiber μ W A D x else 0) = p * ∑ x, fiber μ W A D x := by
  have hh := congrFun (balance h hv) D
  apply sub_eq_zero.mp
  rw [mul_sum,← sum_sub_distrib]
  refine Eq.trans ?_ hh
  unfold push
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : W x ∩ A = D <;> simp [fiber,hx,offset]

lemma fiber_miss (h : ProductOn μ W p (insert v A)) (hv : v ∉ A) (D : Finset V) :
    ∑ x, (if v ∈ W x then 0 else fiber μ W A D x) = (1-p) * ∑ x, fiber μ W A D x := by
  rw [sub_mul,one_mul,← fiber_split h hv,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split <;> simp

omit [Fintype E] in
lemma off_bounds (hn : ∀ x, 0 ≤ μ x) (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (hs : ∀ x, q*(F x).card ≤ p) (D : Finset V) (Z : Finset E) :
    0 ≤ ∑ x, fiber μ W A D x * off v W F q x Z ∧
    ∑ x, fiber μ W A D x * off v W F q x Z ≤ ∑ x, fiber μ W A D x := by
  have hl : 0 < 1-p := by linarith
  constructor
  · apply sum_nonneg
    intro x _
    apply mul_nonneg (fiber_nn hn _ _ _ _)
    unfold off
    split
    · exact le_rfl
    · exact (avoid_bound hp' hq hq' _ Z (hs x)).1
  · calc
      _ ≤ ∑ x, (if v ∈ W x then 0 else fiber μ W A D x) * (1/(1-p)) := by
        refine sum_le_sum fun x _ => ?_
        unfold off
        split
        · simp
        · exact mul_le_mul_of_nonneg_left (avoid_bound hp' hq hq' _ Z (hs x)).2
            (fiber_nn hn _ _ _ _)
      _ = _ := by rw [← sum_mul,fiber_miss h hv]; field_simp

omit [Fintype E] in
lemma corr_bounds (hn : ∀ x, 0 ≤ μ x) (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (hs : ∀ x, q*(F x).card ≤ p) (D : Finset V) (Z : Finset E) :
    0 ≤ correction μ W F A v p q D Z ∧ correction μ W F A v p q D Z ≤ 1/p := by
  obtain ⟨hl,hu⟩ := off_bounds hn h hv hp' hq hq' hs D Z
  unfold correction
  dsimp only
  split_ifs with he
  · exact ⟨zero_le_one,(le_div_iff₀ hp).mpr (by linarith)⟩
  have hh := lt_of_le_of_ne (hl.trans hu) (Ne.symm he)
  refine ⟨div_nonneg (sub_nonneg.mpr hu) (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm p]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hl) hp.le

lemma corr_mean (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (hp : 0 < p) (hq : 0 < q) (hq' : q < 1) (F : X → Finset E) (D : Finset V) :
    ∑ Z, ber q Z * correction μ W F A v p q D Z = 1 := by
  let w := fiber μ W A D
  have hh : ∑ Z, ber q Z * (∑ x, w x * off v W F q x Z) = (1-p) * ∑ x, w x := by
    simp only [mul_sum]
    rw [sum_comm,← mul_sum,← fiber_miss h hv]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : v ∈ W x
    · simp [off,hx]
    · simp only [off,hx,if_false,mul_left_comm (ber q _) (w x),← mul_sum,avoid_mean hq hq',mul_one]
      rfl
  by_cases h0 : ∑ x, w x = 0
  · simp [correction,show ∑ x, fiber μ W A D x = 0 from h0,ber_sum]
  simp only [correction,show (∑ x, fiber μ W A D x) ≠ 0 from h0,if_false,
    ← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,ber_sum,one_mul]
  change ((∑ x, w x) - ∑ Z, ber q Z * (∑ x, w x * off v W F q x Z)) / _ = _
  rw [hh,div_eq_iff (mul_ne_zero hp.ne' h0)]
  ring

def density (μ : X → ℝ) (W : X → Finset V) (F : X → Finset E)
    (A : Finset V) (v : V) (p q : ℝ) (x : X) (Z : Finset E) :=
  if v ∈ W x then correction μ W F A v p q (W x ∩ A) Z else avoid q (F x) Z

lemma density_mean (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (hp : 0 < p) (hq : 0 < q) (hq' : q < 1) (F : X → Finset E) (x : X) :
    ∑ Z, ber q Z * density μ W F A v p q x Z = 1 := by
  by_cases hx : v ∈ W x
  · simp only [density,hx,if_true,corr_mean h hv hp hq hq']
  · simp only [density,hx,if_false,avoid_mean hq hq']

omit [Fintype E] in
lemma density_bounds (hn : ∀ x, 0 ≤ μ x) (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (hs : ∀ x, q*(F x).card ≤ p) (x : X) (Z : Finset E) :
    0 ≤ density μ W F A v p q x Z ∧ density μ W F A v p q x Z ≤ 1/p := by
  unfold density
  split
  · exact corr_bounds hn h hv hp hp' hq hq' hs _ _
  · obtain ⟨hl,hu⟩ := avoid_bound hp' hq hq' _ Z (hs x)
    exact ⟨hl,hu.trans (one_div_le_one_div_of_le hp (by linarith))⟩

omit [Fintype E] in
lemma density_fiber (hn : ∀ x, 0 ≤ μ x) (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (hs : ∀ x, q*(F x).card ≤ p) (Z : Finset E) (D : Finset V) :
    ∑ x, fiber μ W A D x * density μ W F A v p q x Z = ∑ x, fiber μ W A D x := by
  let w := fiber μ W A D
  calc
    _ = (∑ x, w x * off v W F q x Z) +
          (∑ x, if v ∈ W x then w x else 0) * correction μ W F A v p q D Z := by
      rw [sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : W x ∩ A = D <;> by_cases hw : v ∈ W x <;>
        simp [density,off,w,fiber,hx,hw]
    _ = _ := by
      dsimp only [w]
      rw [fiber_split h hv]
      unfold correction
      dsimp only
      split_ifs with he
      · obtain ⟨hl,hu⟩ := off_bounds hn h hv hp' hq hq' hs D Z
        rw [he] at hu ⊢
        linarith
      · rw [mul_div_cancel₀ _ (mul_ne_zero hp.ne' he)]
        ring

omit [Fintype E] in
lemma fresh_tail (hn : ∀ x, 0 ≤ μ x) (h : ProductOn μ W p (insert v A)) (hv : v ∉ A)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (hs : ∀ x, q*(F x).card ≤ p) (Z : Finset E) :
    ProductOn (fun x => μ x * density μ W F A v p q x Z) W p A := by
  let w := fun x => μ x * density μ W F A v p q x Z
  let tail := fun x => W x ∩ A
  have he : push w tail = push μ tail := by
    funext D
    refine Eq.trans ?_ (density_fiber hn h hv hp hp' hq hq' hs Z D)
    unfold push
    exact sum_congr rfl fun x _ => by by_cases hx : W x ∩ A = D <;> simp [fiber,w,hx,tail]
  intro T ht
  have hh := congrArg (fun ν => mass ν (fun D => T ⊆ D)) he
  dsimp only at hh
  rw [push_event,push_event] at hh
  simp only [tail,subset_inter_iff,ht,and_true] at hh
  exact hh.trans (h _ (ht.trans (subset_insert _ _)))

omit [Fintype V] [Fintype E] in
lemma density_safe {x : X} {Z : Finset E}
    (h : 0 < density μ W F A v p q x Z) (hf : v ∈ W x → F x = ∅) :
    Disjoint Z (F x) := by
  by_cases hx : v ∈ W x
  · simp [hf hx]
  by_contra hn
  simp [density,hx,avoid,hn] at h

end Comparison.Edges
