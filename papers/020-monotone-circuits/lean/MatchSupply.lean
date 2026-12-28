import ScaleLimit
import SparseSample

/-! The exact sparse-column input to the matching proof. Fixed cells
are padded independently before applying the full-dimensional result. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag Filter
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {p q z : ℝ} {Q : Law (V → B)} {T : Finset V} {o : B} {y : V → B}

theorem downward {P : Sparse.Law (Finset V)} (c : Sparse.Coupling P q (1/25))
    (H : Finset V → Prop) (h : ∀ U W, W ⊆ U → H U → H W) :
    P.prob H ≤ mass (ber q) H + 1/25 := by
  let f (U : Finset V) : ℝ := if H U then 1 else 0
  have he : P.prob H = ∑ U, ∑ W, c.m U W * f U := by
    change P.E f = _
    rw [P.expand]
    exact sum_congr rfl fun U _ => by rw [← sum_mul,c.row]
  have he' : mass (ber q) H = ∑ U, ∑ W, c.m U W * f W := by
    rw [sum_comm]
    unfold mass
    refine sum_congr rfl fun W _ => ?_
    have ht : ∑ U, c.m U W = ber q W := c.product W
    rw [← sum_mul,ht]
    simp [f,mul_ite]
  rw [he,he']
  apply le_trans _ (add_le_add (le_refl _) c.error)
  rw [← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun W _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (c.nn U W)
  by_cases hu : H U
  · by_cases hw : W ⊆ U
    · simp [f,Sparse.lost,hu,hw,h U W hw hu]
    · by_cases hh : H W <;> norm_num [f,Sparse.lost,hh,hu,hw]
  · have hi : 0 ≤ f W := by unfold f; split <;> norm_num
    have hj : 0 ≤ Sparse.lost U W := by unfold Sparse.lost; split <;> norm_num
    rw [show f U = 0 by simp [f,hu]]
    exact add_nonneg hi hj

def fill (T : Finset V) (x : (V → B) × (V → B)) : V → B :=
  fun i => if i ∈ T then x.2 i else x.1 i

variable [Nonempty B]

def pad (_T : Finset V) (Q : Law (V → B)) :=
  Q.pair (Law.uniform (V → B))

def padded (T : Finset V) (Q : Law (V → B)) :=
  (Sparse.Law.ofMass (pad T Q).wt (pad T Q).nn (pad T Q).total).map (fill T)

omit [DecidableEq B] in
lemma pad_prob (Q : Law (V → B)) (H : (V → B) → Prop) (T : Finset V) :
    (padded T Q).prob H = mass (pad T Q).wt (fun x => H (fill T x)) := by
  change (∑ x, (pad T Q).wt x * (if H (fill T x) then (1:ℝ) else 0)) = _
  simp [mass,mul_ite]

lemma pad_pattern (hz : 0 < z) (hz' : z ≤ Fintype.card B)
    (pat : Pattern z Q T) (C : Finset V) (w : V → B) :
    (padded T Q).prob (fun a => ∀ i ∈ C, a i = w i) ≤ (z⁻¹)^C.card := by
  let ν := Law.uniform (V → B)
  have hc : Cap z ν.wt pointers := cap_mono pointer_cap hz hz'
  have hu := cap_mass hc (record (C ∩ T) w)
  simp only [record_iff,card_record] at hu
  have ht := pat (C \ T) sdiff_disjoint w
  rw [pad_prob]
  have he := (Q.rectangle ν (fun a => ∀ i ∈ C \ T, a i = w i)
    (fun a => ∀ i ∈ C ∩ T, a i = w i)).le
  apply (mass_subset (pad T Q).nn ?_).trans (he.trans ?_)
  · intro x _ h
    constructor
    · intro i hi
      have hh := h i (mem_sdiff.mp hi).1
      simpa only [fill,if_neg (mem_sdiff.mp hi).2] using hh
    · intro i hi
      have hh := h i (mem_inter.mp hi).1
      simpa only [fill,if_pos (mem_inter.mp hi).2] using hh
  · rw [← card_sdiff_add_card_inter C T,pow_add,inv_pow,inv_pow]
    exact mul_le_mul ht hu (mass_nn ν.nn _) (by positivity)

lemma padded_mass (o : B) (hf : Fixed Q T y) (U : (V → B) → Prop) :
    mass Q.wt U ≤ ((padded T Q).map (Hits o)).prob
        (fun W => ∃ a, 0 < Q.wt a ∧ U a ∧ Labels o (T \ Hits o y) (T ∩ Hits o y) W a) := by
  let H (W : Finset V) := ∃ a, 0 < Q.wt a ∧ U a ∧ Labels o (T \ Hits o y) (T ∩ Hits o y) W a
  change _ ≤ (padded T Q).prob (fun a => H (Hits o a))
  rw [pad_prob]
  let ν := Law.uniform (V → B)
  have he := Q.rectangle ν U (fun _ => True)
  rw [ν.all,mul_one] at he
  rw [← he]
  refine mass_subset (pad T Q).nn fun x hx hu => ?_
  have hq : 0 < Q.wt x.1 := pos_of_mul_pos_left hx (ν.nn _)
  refine ⟨x.1,hq,hu.1,?_⟩
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact fixed_one o hf _ hq hi
  · obtain ⟨hw,hT⟩ := mem_sdiff.mp hi
    by_cases h : i ∈ T
    · exact fixed_one o hf _ hq (mem_inter.mpr ⟨h,by_contradiction fun hn => hT (mem_sdiff.mpr ⟨h,hn⟩)⟩)
    · exact mem_filter.mpr ⟨mem_univ _,by simpa [fill,h] using (mem_filter.mp hw).2⟩

omit [DecidableEq B] in
lemma union_mass (hp : 0 < p) (h1 : p ≤ 1) (H : Finset V → Prop) :
    mass (ber (p*(1-p)+p)) H =
      ∑ W : Finset V, ber p W * mass (ber p) (fun Z => H (W ∪ Z)) := by
  let P := Law.product V hp.le h1
  let f (a : Finset V × Finset V) := a.1 ∪ a.2
  have he : push (P.pair P).wt f = ber (p*(1-p)+p) := by
    funext U
    rw [← Frag.union hp p]
    simp [push,Fintype.sum_prod_type,Law.pair,P,Law.product,f,mul_sum,mul_ite]
  rw [← he,push_event,Law.pair_mass]
  rfl

def SparseInput :=
  ∀ (b : ℕ), 2 ≤ b → ∀ α : ℝ, 0 < α → ∃ z, 0 < z ∧ z < (b:ℝ) ∧
    ∀ᶠ N : ℕ in atTop, ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Nonempty B], Fintype.card V = N → Fintype.card B = b →
      ∀ (P : Sparse.Law (V → B)) (o : B),
        (∀ (C : Finset V) (w : V → B), P.prob (fun a => ∀ i ∈ C, a i = w i) ≤ (z⁻¹)^C.card) →
        ∀ q : ℝ, 0 < q → q ≤ (N:ℝ)^(-α) →
        Nonempty (Sparse.Coupling (P.map (Hits o)) q (1/25))

theorem all_supply (hs : SparseInput) : AllSupply := by
  intro b hb α ha
  obtain ⟨z,hz,hz',hh⟩ := hs b hb α ha
  refine ⟨z,hz,hz',?_⟩
  filter_upwards [hh] with N hN
  intro V B _ _ _ _ _ hv hb o p hp hp' hq T y Q hf pat U hu
  let H (W : Finset V) := ∃ a, 0 < Q.wt a ∧ U a ∧ Labels o (T \ Hits o y) (T ∩ Hits o y) W a
  have hm : ∀ A W, W ⊆ A → H A → H W := by
    rintro A W h ⟨a,ha,hu,hl⟩
    refine ⟨a,ha,hu,(union_subset_union (Subset.refl _) ?_).trans hl⟩
    intro v hv
    exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have h1 : p ≤ 1 := by linarith
  obtain ⟨C⟩ := hN V B hv hb (padded T Q) o (pad_pattern hz (by rw [hb]; exact hz'.le) pat)
    (p*(1-p)+p) (by nlinarith) (le_trans (by nlinarith) hq)
  have hl := hu.trans ((padded_mass o hf U).trans (downward C H hm))
  have hg : 1/5 ≤ mass (ber (p*(1-p)+p)) H := by linarith
  exact hg.trans_eq (union_mass hp h1 H)

end Comparison.Matching
