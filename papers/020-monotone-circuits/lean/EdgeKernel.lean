import EdgeStep

/-! Composition of the sequential samples, retaining pointwise conditional
bounds as well as unconditional product marginals. -/
noncomputable section
namespace Comparison.Edges
open Finset Frag
open scoped Classical
variable {X E V : Type} [Fintype X] [Fintype E] [DecidableEq E] [DecidableEq V]
  {p q : ℝ} {μ : X → ℝ} {F : X → Finset E}

def Upper (π : Finset E → ℝ) (T : Finset E) := mass π (fun U => T ⊆ U)

structure Kernel (μ : X → ℝ) (F : X → Finset E) (p q : ℝ)
    (K : X → Finset E → ℝ) : Prop where
  nn : ∀ x U, 0 ≤ K x U
  full : ∀ x, ∑ U, K x U = 1
  safe : ∀ x U, 0 < K x U → Disjoint U (F x)
  cap : ∀ x T, Upper (K x) T ≤ (q/p)^T.card
  prod : ∀ T, ∑ x, μ x * Upper (K x) T = q^T.card

def splice (B Z U : Finset E) := (Z ∩ B) ∪ (U \ B)

omit [Fintype E] in
lemma splice_iff (B Z U T : Finset E) :
    T ⊆ splice B Z U ↔ T ∩ B ⊆ Z ∧ T \ B ⊆ U := by
  constructor
  · intro h
    constructor
    · intro e he
      obtain ⟨ht,hb⟩ := mem_inter.mp he
      rcases mem_union.mp (h ht) with hh|hh
      · exact (mem_inter.mp hh).1
      · exact ((mem_sdiff.mp hh).2 hb).elim
    · intro e he
      obtain ⟨ht,hb⟩ := mem_sdiff.mp he
      rcases mem_union.mp (h ht) with hh|hh
      · exact (hb (mem_inter.mp hh).2).elim
      · exact (mem_sdiff.mp hh).1
  · rintro ⟨h,h'⟩ e he
    by_cases hb : e ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨h (mem_inter.mpr ⟨he,hb⟩),hb⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h' (mem_sdiff.mpr ⟨he,hb⟩),hb⟩)

def join (q : ℝ) (B : Finset E) (f : X → Finset E → ℝ)
    (K : Finset E → X → Finset E → ℝ) (x : X) :=
  push (fun a : Finset E × Finset E => ber q a.1 * f x a.1 * K a.1 x a.2)
    (fun a => splice B a.1 a.2)

omit [Fintype X] in
theorem join_upper (B : Finset E) (f : X → Finset E → ℝ)
    (K : Finset E → X → Finset E → ℝ) (x : X) (T : Finset E) :
    Upper (join q B f K x) T = ∑ Z, if T ∩ B ⊆ Z then
      ber q Z * f x Z * Upper (K Z x) (T \ B) else 0 := by
  unfold Upper join
  rw [push_event]
  unfold mass
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hz : T ∩ B ⊆ Z <;> simp [splice_iff,hz,mul_sum,mul_ite]

omit [Fintype X] in
theorem tilt_cap {f : Finset E → ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q)
    (hq' : q ≤ 1) (h : ∀ Z, f Z ≤ 1/p) (h1 : ∑ Z, ber q Z * f Z = 1)
    (T : Finset E) :
    (∑ Z, if T ⊆ Z then ber q Z * f Z else 0) ≤ (q/p)^T.card := by
  by_cases ht : T = ∅
  · simp [ht,h1]
  have hc : 1 ≤ T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  calc
    _ ≤ (∑ Z, if T ⊆ Z then ber q Z else 0) * (1/p) := by
      rw [sum_mul]
      refine sum_le_sum fun Z _ => ?_
      split
      · exact mul_le_mul_of_nonneg_left (h Z) (ber_nn hq.le hq' _)
      · simp
    _ = q^T.card / p := by rw [contains hq,one_div,div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by simpa using pow_le_pow_of_le_one hp.le hp' hc)

lemma compose {f : X → Finset E → ℝ} {K : Finset E → X → Finset E → ℝ}
    {H : X → Finset E} {B : Finset E}
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hb : ∀ x Z, 0 ≤ f x Z ∧ f x Z ≤ 1/p)
    (hm : ∀ x, ∑ Z, ber q Z * f x Z = 1)
    (hs : ∀ x Z, 0 < f x Z → Disjoint Z (F x ∩ B))
    (hH : ∀ x e, e ∈ F x → e ∉ B → e ∈ H x)
    (h : ∀ Z, Kernel (fun x => μ x * f x Z) H p q (K Z)) :
    Kernel μ F p q (join q B f K) := by
  refine ⟨fun x => push_nn (fun a => mul_nonneg
      (mul_nonneg (ber_nn hq.le hq' _) (hb x _).1) ((h _).nn x _)) _,?_,?_,?_,?_⟩
  · intro x
    have hh := join_upper (q := q) B f K x ∅
    simpa [Upper,mass,fun z => (h z).full x,hm] using hh
  · intro x U hu
    obtain ⟨⟨Z,T⟩,ha,rfl⟩ := push_pos hu
    have hT := (h Z).safe x T (pos_of_mul_pos_right ha
      (mul_nonneg (ber_nn hq.le hq' _) (hb _ _).1))
    have hZ := hs x Z (pos_of_mul_pos_right
      (pos_of_mul_pos_left ha ((h Z).nn _ _)) (ber_nn hq.le hq' _))
    apply disjoint_left.mpr
    intro e he hf
    rcases mem_union.mp he with he|he
    · exact disjoint_left.mp hZ (mem_inter.mp he).1 (mem_inter.mpr ⟨hf,(mem_inter.mp he).2⟩)
    · exact disjoint_left.mp hT (mem_sdiff.mp he).1 (hH _ _ hf (mem_sdiff.mp he).2)
  · intro x T
    rw [join_upper]
    have hh := tilt_cap hp hp' hq hq' (fun Z => (hb x Z).2) (hm x) (T ∩ B)
    have ht := card_sdiff_add_card_inter T B
    conv_rhs => rw [← ht,add_comm,pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (q/p)^(T \ B).card))
    rw [sum_mul]
    refine sum_le_sum fun Z _ => ?_
    split
    · exact mul_le_mul_of_nonneg_left ((h Z).cap _ _)
        (mul_nonneg (ber_nn hq.le hq' _) (hb x Z).1)
    · simp
  · intro T
    simp only [join_upper,mul_sum]
    rw [sum_comm]
    have ht := card_sdiff_add_card_inter T B
    conv_rhs => rw [← ht,add_comm,pow_add,← contains hq (T ∩ B)]
    rw [sum_mul]
    refine sum_congr rfl fun Z _ => ?_
    by_cases hh : T ∩ B ⊆ Z
    · simp only [hh,if_true]
      rw [← (h Z).prod (T \ B),mul_sum]
      exact sum_congr rfl fun x _ => by ring
    · simp [hh]

theorem empty_kernel (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (ht : ∑ x, μ x = 1) (hf : ∀ x, F x = ∅) :
    Kernel μ F p q (fun _ => ber q) := by
  refine ⟨fun _ => ber_nn hq.le hq',fun _ => ber_sum _ _,fun x _ _ => by simp [hf],?_,?_⟩
  · intro x T
    rw [Upper,ber_contains hq]
    exact pow_le_pow_left₀ hq.le (le_div_iff₀ hp |>.mpr (mul_le_of_le_one_right hq.le hp')) _
  · intro T
    simp only [Upper,ber_contains hq,← sum_mul,ht,one_mul]

variable [Fintype V] {W : X → Finset V} {A : Finset V}

def block (assign : E → V) (v : V) := univ.filter fun e => assign e = v

/-- Process the active vertices in any order. W is the product sample,
all other choices are functions of the input atom x. -/
theorem couple_on (assign : E → V) (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q)
    (hq' : q < 1) (hn : ∀ x, 0 ≤ μ x) (h : ProductOn μ W p A)
    (hf : ∀ x e, e ∈ F x → assign e ∈ A ∧ assign e ∉ W x)
    (hs : ∀ x v, q*(F x ∩ block assign v).card ≤ p) :
    ∃ K, Kernel μ F p q K := by
  induction A using Finset.induction_on generalizing μ F with
  | empty =>
    refine ⟨_,empty_kernel hp (by linarith) hq hq'.le h.total ?_⟩
    exact fun x => eq_empty_of_forall_not_mem fun e he => not_mem_empty _ (hf x e he).1
  | @insert v A hv ih =>
    let B := block assign v
    let H x := F x \ B
    let F' x := F x ∩ B
    let f := density μ W F' A v p q
    have hb (x Z) : 0 ≤ f x Z ∧ f x Z ≤ 1/p :=
      density_bounds hn h hv hp hp' hq hq' (fun x => hs x v) x Z
    have hh (Z : Finset E) : ∃ K, Kernel (fun x => μ x * f x Z) H p q K := by
      refine ih (fun x => mul_nonneg (hn _) (hb x Z).1)
        (fresh_tail hn h hv hp hp' hq hq' (fun x => hs x v) Z) ?_ ?_
      · intro x e he
        obtain ⟨hx,hb⟩ := mem_sdiff.mp he
        obtain ⟨ha,hw⟩ := hf x e hx
        exact ⟨(mem_insert.mp ha).resolve_left (fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)),hw⟩
      · intro x u
        exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
          (inter_subset_inter_right sdiff_subset))) hq.le) (hs x u)
    choose K hK using hh
    refine ⟨_,compose hp (by linarith) hq hq'.le hb (density_mean h hv hp hq hq' F')
      ?_ (fun _ _ he hn => mem_sdiff.mpr ⟨he,hn⟩) hK⟩
    intro x Z hz
    refine density_safe (F := F') (x := x) hz fun hvw => eq_empty_of_forall_not_mem fun e he => ?_
    obtain ⟨he',hb'⟩ := mem_inter.mp he
    exact (hf x e he').2 (by rw [(mem_filter.mp hb').2]; exact hvw)

/-- Finite forbidden-edge coupling. Marginal equality is on the full
power set, and the containment bound holds for every individual atom. -/
theorem edge_couple {t : ℕ} (assign : E → V) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hq : 0 < q) (hq' : q < 1) (ht : q*t ≤ p)
    (hn : ∀ x, 0 ≤ μ x) (hw : push μ W = ber p)
    (hf : ∀ x e, e ∈ F x → assign e ∉ W x)
    (hs : ∀ x v, (F x ∩ block assign v).card ≤ t) :
    ∃ K, Kernel μ F p q K ∧ (fun Z => ∑ x, μ x * K x Z) = ber q := by
  have hh : ProductOn μ W p univ := by
    intro T _
    rw [← ber_contains hp T,← hw,push_event]
  obtain ⟨K,hK⟩ := couple_on assign hp hp' hq hq' hn hh
    (fun x e he => ⟨mem_univ _,hf x e he⟩)
    (fun x v => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs x v)) hq.le).trans ht)
  refine ⟨K,hK,by_contains ?_⟩
  intro T
  rw [ber_contains hq,← hK.prod]
  simp only [Upper,mass,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : T ⊆ Z <;> simp [h]

end Comparison.Edges
