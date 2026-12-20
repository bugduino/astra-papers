import Rare
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I X D : Type} [Fintype X]

lemma union_count (s : Finset I) (bad : I → X → Prop) {P : X → Prop}
    (h : ∀ x, P x → ∃ i ∈ s, bad i x) {B : ℝ} (hb : ∀ i ∈ s, ntrue (bad i) ≤ B) :
    ntrue P ≤ s.card * B := by
  let f (i : I) := univ.filter (bad i)
  have incl : univ.filter P ⊆ s.biUnion f := by
    intro x hx
    obtain ⟨i,hi,t⟩ := h x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  rw [ntrue_card]
  have z : ((univ.filter P).card : ℝ) ≤ ∑ i ∈ s, ((f i).card : ℝ) := by
    exact_mod_cast (card_le_card incl).trans (card_biUnion_le)
  refine z.trans ?_
  simpa using sum_le_sum (s:=s) (f:=fun i => ((f i).card : ℝ)) (g:=fun _ => B)
    (fun i hi => by simpa [ntrue_card,f] using hb i hi)

lemma ntrue_small {P : X → Prop} (hp : ∀ x, ¬ P x) : ntrue P = 0 := by
  simp [ntrue,hp]

def exchange {ι : Type} [DecidableEq ι] {W : ι → Type} (i : ι) :
    ((∀ j, W j) × W i) ≃ ((∀ j, W j) × W i) where
  toFun x := (Function.update x.1 i x.2, x.1 i)
  invFun x := (Function.update x.1 i x.2, x.1 i)
  left_inv x := by simp
  right_inv x := by simp

lemma slice {ι : Type} [DecidableEq ι] [Fintype ι] {W : ι → Type} [∀ i, Fintype (W i)] (i : ι)
    (P : (∀ j, W j) → Prop) {B : ℝ}
    (h : ∀ x, ntrue (fun y => P (Function.update x i y)) ≤ B) :
    ntrue P * Fintype.card (W i) ≤ Fintype.card (∀ j, W j) * B := by
  let f (a : (∀ j, W j) × W i) := if P a.1 then (1:ℝ) else 0
  have eq : ntrue P * Fintype.card (W i) = ∑ a, f a := by
    rw [Fintype.sum_prod_type]
    simp only [f,ntrue,sum_mul,sum_const,card_univ,nsmul_eq_mul]
    apply sum_congr rfl; intro x _; by_cases hx : P x <;> simp [hx]
  rw [eq,← Equiv.sum_comp (exchange (W:=W) i),Fintype.sum_prod_type]
  simpa using sum_le_sum (s:=univ)
    (f:=fun x => ntrue fun y => P (Function.update x i y)) (g:=fun _ => B)
    (fun x _ => h x)

lemma interval_count {m : ℕ} (P : Fin m → Prop) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x, P x → ∀ y, P y → |(x.val:ℝ) - y.val| ≤ B) :
    ntrue P ≤ B+1 := by
  let T := univ.filter P
  rw [ntrue_card]
  by_cases ne : T.Nonempty
  · let i := T.min' ne
    let j := T.max' ne
    have d := (abs_le.mp (h j (mem_filter.mp (max'_mem T ne)).2 i
      (mem_filter.mp (min'_mem T ne)).2)).2
    have c : T.image Fin.val ⊆ range (j.val+1) \ range i.val := by
      intro k hk
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
      have lo : i.val ≤ x.val := min'_le T x hx
      have hi : x.val ≤ j.val := le_max' T x hx
      simp only [mem_sdiff,mem_range]; omega
    have hi : i.val ≤ j.val := min'_le T j (max'_mem T ne)
    have t := card_le_card c
    rw [card_image_of_injective _ Fin.val_injective,card_sdiff
      (range_mono (Nat.le_succ_of_le hi)),card_range,card_range] at t
    have t' : (T.card : ℝ) + i.val ≤ j.val + (1:ℝ) := by exact_mod_cast (show T.card+i.val ≤ j.val+1 by omega)
    change (T.card:ℝ) ≤ _
    linarith
  · change (T.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp; linarith

theorem scalar_slice {ι : Type} [DecidableEq ι] [Fintype ι] {m : ι → ℕ} (i : ι) (hpos : 0 < m i)
    (F : (∀ j, Fin (m j)) → ℝ) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ x (u v : Fin (m i)), |(u.val:ℝ) - v.val| ≤
      |F (Function.update x i (u : Fin (m i))) - F (Function.update x i (v : Fin (m i)))|) :
    ntrue (fun x => |F x| ≤ E) ≤ Fintype.card (∀ j, Fin (m j)) * ((2*E+1)/(m i:ℝ)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hpos : (0:ℝ) < m i)]
  have t := slice (W:=fun j => Fin (m j)) i (fun x => |F x| ≤ E) (B:=2*E+1)
  simp only [Fintype.card_fin] at t
  apply t
  intro x
  apply interval_count _ (by positivity)
  intro u hu v hv
  exact (h x u v).trans ((abs_sub _ _).trans (by linarith))
end
end Astra.Finite
