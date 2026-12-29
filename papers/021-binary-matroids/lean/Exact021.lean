import Applications021

/-!
The ordinary real rank and nonnegative rank of the full binary table.
The incidence factor has independent columns by single basis exchanges.
For the parity factor we give a Walsh right inverse, with the zero word
omitted exactly as in the definition of the table.
-/

namespace Exact021
noncomputable section
open Finset Binary021 Applications021 StrictRank
open scoped Classical Matrix

variable {E B : Type} [Fintype E] [Fintype B]

private def R (E B : Type) [Fintype E] [Fintype B] :
    Matrix (Bases E B) (Ground E B) ℝ :=
  Matrix.of fun s v => inc s.val v

private def C (E B : Type) [Fintype E] [Fintype B] :
    Matrix (Ground E B) (Nonzero E B) ℝ :=
  Matrix.of fun v y => 1 - inc (orthogonal y) v

/-- Equal indices give a coordinate unit. Distinct indices give a
ground element that links those two coordinate units. -/
private def link (i j : E × B) : Ground E B := by
  let u : Bits E B := fun a b => if (a,b) = i ∨ (a,b) = j then 1 else 0
  refine ⟨u, ?_, ?_⟩
  · intro h
    have hh := congrFun (congrFun h i.1) i.2
    simp [u] at hh
  · have hs : blocks u ⊆ {i.1, j.1} := by
      intro a ha
      by_contra hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      apply (mem_filter.mp ha).2
      funext b
      simp [u, Prod.ext_iff, hn.1, hn.2]
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

private def unitRow (i : E × B) : Ground E B := link i i

private theorem unit_dot (i : E × B) (y : Bits E B) :
    dot (unitRow i).val y = y i.1 i.2 := by
  simp [unitRow, link, dot, Prod.ext_iff, ite_and, ite_mul, ← ite_sum_zero]

private def swapRow (i : E × B) (u : Ground E B) (j : E × B) :=
  if j = i then u else unitRow j

private def invertibleRows (w : E × B → Ground E B) : Prop :=
  Function.Bijective (fun y : Bits E B => fun i => dot (w i).val y)

private theorem units_bijective : invertibleRows (unitRow (E := E) (B := B)) := by
  unfold invertibleRows
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, Fintype.card_congr (Equiv.curry E B (ZMod 2)).symm⟩
  intro x y he
  funext a b
  simpa only [unit_dot] using congrFun he (a,b)

/-- The unchanged rows recover every coordinate except i. The new
row then recovers i, since its coefficient there is nonzero. -/
private theorem swap_bijective (i : E × B) (u : Ground E B) (hu : u.val i.1 i.2 ≠ 0) :
    invertibleRows (swapRow i u) := by
  unfold invertibleRows
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, Fintype.card_congr (Equiv.curry E B (ZMod 2)).symm⟩
  intro x y he
  have off (j : E × B) (hj : j ≠ i) : x j.1 j.2 = y j.1 j.2 := by
    simpa only [swapRow, if_neg hj, unit_dot] using congrFun he j
  have on : dot u.val x = dot u.val y := by simpa [swapRow] using congrFun he i
  have hz : (∑ j : E × B, u.val j.1 j.2 * (x j.1 j.2 - y j.1 j.2)) = 0 := by
    rw [Fintype.sum_prod_type]
    simpa only [dot, mul_sub, sum_sub_distrib] using sub_eq_zero.mpr on
  rw [sum_eq_single_of_mem i (mem_univ i)
      (fun j _ hj => by rw [off j hj, sub_self, mul_zero])] at hz
  have hi := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)
  funext a b
  by_cases h : (a,b) = i
  · simpa only [← h] using hi
  · exact off (a,b) h

private theorem row_sum (z : Ground E B → ℝ) (hz : (R E B).mulVecLin z = 0)
    (w : E × B → Ground E B) (hw : invertibleRows w) :
    ∑ i, z (w i) = 0 := by
  have hi : Function.Injective w := by
    intro i j h
    by_contra hn
    obtain ⟨y,hy⟩ := hw.2 (fun k => if i = k then 1 else 0)
    have h₁ : dot (w i).val y = 1 := by simpa using congrFun hy i
    have h₀ : dot (w j).val y = 0 := by simpa [hn] using congrFun hy j
    rw [h,h₀] at h₁
    exact zero_ne_one h₁
  let s : Bases E B := ⟨univ.image w, w, hw, rfl⟩
  have h := congrFun hz s
  change (∑ u, inc (univ.image w) u * z u) = 0 at h
  simp only [inc, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at h
  rwa [sum_image (fun _ _ _ _ e => hi e)] at h

private theorem rank_R (E B : Type) [Fintype E] [Fintype B] :
    (R E B).rank = Fintype.card (Ground E B) := by
  have inj : Function.Injective (R E B).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have base := row_sum z hz unitRow units_bijective
    have exch (i : E × B) (u : Ground E B) (hu : u.val i.1 i.2 ≠ 0) :
        z u = z (unitRow i) := by
      have ex := row_sum z hz _ (swap_bijective i u hu)
      have eq := ex.trans base.symm
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ
        (fun j => z (unitRow j)) (mem_univ i)] at eq
      have rest : (∑ j ∈ univ.erase i, z (swapRow i u j)) =
          ∑ j ∈ univ.erase i, z (unitRow j) := by
        apply sum_congr rfl
        intro j hj
        rw [swapRow, if_neg (mem_erase.mp hj).1]
      rw [rest, swapRow, if_pos rfl] at eq
      exact add_right_cancel eq
    funext u
    obtain ⟨a,ha⟩ := Function.ne_iff.mp u.property.1
    obtain ⟨b,hb⟩ := Function.ne_iff.mp ha
    let i := (a,b)
    have same (j : E × B) : z (unitRow j) = z u := by
      have hj := exch j (link i j) (by simp [link])
      have hi := exch i (link i j) (by simp [link])
      exact hj.symm.trans (hi.trans (exch i u hb).symm)
    simp_rw [same] at base
    rw [sum_const, card_univ, nsmul_eq_mul] at base
    have hn : (Fintype.card (E × B) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    exact (mul_eq_zero.mp base).resolve_left hn
  exact (LinearMap.finrank_range_of_inj inj).trans (Module.finrank_pi ℝ)

private def D (E B : Type) [Fintype E] [Fintype B] :
    Matrix (Nonzero E B) (Ground E B) ℝ :=
  Matrix.of fun y v => -2 * walsh E B y.val v.val * (Fintype.card (Word E B) : ℝ)⁻¹

private theorem walsh_zero (y : Bits E B) : walsh E B y 0 = 1 := by
  simp [walsh, dotW, dotB]

private theorem parity (u : Ground E B) (y : Nonzero E B) :
    C E B u y * (-2) = walsh E B y.val u.val - walsh E B y.val 0 := by
  have h : dotW y.val u.val = dot u.val y.val := by
    simp only [dotW, dotB, dot, mul_comm]
  rw [walsh_zero]
  simp only [C, Matrix.of_apply, inc, orthogonal, mem_filter, mem_univ, true_and,
    walsh, h, signBit]
  split <;> norm_num

/-- Adjoining the missing zero column does not change this sum. -/
private theorem extend_zero (f : Word E B → ℝ) (hf : f 0 = 0) :
    (∑ y : Nonzero E B, f y.val) = ∑ y, f y := by
  have hs : ∀ y : Word E B, y ∈ univ.erase 0 ↔ y ≠ 0 := by simp
  rw [← sum_subtype (univ.erase 0) hs f]
  simpa only [hf, add_zero] using sum_erase_add univ f (mem_univ 0)

/-- Twice the negative parity indicator is the nontrivial character
minus the trivial one. Walsh orthogonality therefore recovers each row. -/
private theorem right_inverse (E B : Type) [Fintype E] [Fintype B] :
    C E B * D E B = 1 := by
  ext u v
  let f (y : Word E B) :=
    walsh E B y u.val * walsh E B y v.val - walsh E B y 0 * walsh E B y v.val
  have zero : f 0 = 0 := by simp [f, walsh, dotW, dotB]
  calc
    _ = (∑ y : Nonzero E B, f y.val) * (Fintype.card (Word E B) : ℝ)⁻¹ := by
      rw [Matrix.mul_apply, sum_mul]
      apply sum_congr rfl
      intro y _
      rw [D, Matrix.of_apply, ← mul_assoc, ← mul_assoc, parity, sub_mul]
    _ = _ := by
      rw [extend_zero f zero]
      unfold f
      rw [sum_sub_distrib, walshOrth, walshOrth, if_neg (Ne.symm v.property.1),
        sub_zero, Matrix.one_apply]
      by_cases h : u = v
      · subst v
        have hn : (Fintype.card (Word E B) : ℝ) ≠ 0 := by positivity
        rw [if_pos rfl, if_pos rfl, mul_inv_cancel₀ hn]
      · rw [if_neg (mt Subtype.ext h), if_neg h, zero_mul]

/-- A nonnegative factorization bounds the rank by its number of terms.
The signs of the factors play no role in this inequality. -/
private theorem rank_bound {X Y J : Type} [Fintype Y] [Fintype J] {A : X → Y → ℝ}
    (fact : Nonnegative A J) : (Matrix.of A).rank ≤ Fintype.card J := by
  obtain ⟨a,b,_,_,h⟩ := fact
  let L : Matrix X J ℝ := Matrix.of fun x j => a j x
  have eq : Matrix.of A = L * Matrix.of b := by
    ext x y
    exact h x y
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans L.rank_le_card_width

/-- The actual table indexed by all bases and nonzero binary words
has real rank exactly the cardinality of the ground set. -/
theorem table_rank (E B : Type) [Fintype E] [Fintype B] :
    (Matrix.of (table (E := E) (B := B))).rank = Fintype.card (Ground E B) := by
  refine le_antisymm (rank_bound (table_upper E B)) ?_
  have eq : Matrix.of (table (E := E) (B := B)) = R E B * C E B := by
    ext s y
    exact table_eq s y
  rw [eq, ← rank_R]
  have h := Matrix.rank_mul_le_left (R E B * C E B) (D E B)
  rwa [Matrix.mul_assoc, right_inverse, Matrix.mul_one] at h

/-- Together with Applications021.table_upper this gives exact
nonnegative rank, without scale or sparsity assumptions. -/
theorem nonnegative_lower {J : Type} [Fintype J]
    (fact : Nonnegative (table (E := E) (B := B)) J) :
    Fintype.card (Ground E B) ≤ Fintype.card J := by
  rw [← table_rank]
  exact rank_bound fact

end
end Exact021
