import Rectangle021
import Toggle021
noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical Matrix
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

theorem excluded {w : α → ℝ} {K : ℕ} (hw : w ∈ boxW α K) :
    (univ.filter fun i => w i = 0).card ≤ K := by
  have he : (∑ i, if w i = 0 then (1:ℝ) else 0) ≤ K := by
    refine le_trans (sum_le_sum fun i _ => ?_) (massLoss hw)
    split
    next h => simp [h]
    next => exact sub_nonneg.mpr (hw.1.2 i)
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using he

/-- After discarding few labels on each side, all summands have low masked rank. -/
theorem supportBound [Nonempty α]
    (C : β → Finset α) (H : ℕ)
    (extract : ∀ s : Finset α, H ≤ s.card → ∃ i, (C i).Nonempty ∧ C i ⊆ s)
    (R Y : Matrix α α ℝ)
    (hR : Rᵀ*R = (Fintype.card α : ℝ) • (1 : Matrix α α ℝ))
    (q h : ℝ) (hq : 0 < q) (hh : 0 ≤ h) (hb : ∀ i j, |Y i j| ≤ h)
    (Bad : γ → γ → Matrix α α ℝ) (p : β → γ) (L : ℕ)
    (low : ∀ s t, (mask Y (Bad s t)).rank ≤ L)
    (localPos : ∀ i j, pays R Y q (prodM (ind (C i)) (ind (C j)) -
         mask (Bad (p i) (p j)) (prodM (ind (C i)) (ind (C j)))))
    (a b : ι → α → ℝ) (ha : ∀ j x, 0 ≤ a j x) (hb' : ∀ j x, 0 ≤ b j x)
    (small : ((((mask Y (Matrix.of fun x y => ∑ j, a j x * b j y)).rank + Fintype.card ι *
       (Fintype.card γ * (Fintype.card γ * L)) : ℕ) : ℝ) * ((Fintype.card α : ℝ)^3 * h^2)) < q^2) :
    ∃ (w v : α → ℝ), (univ.filter fun i => w i = 0).card ≤ Fintype.card ι * H ∧
      (univ.filter fun i => v i = 0).card ≤ Fintype.card ι * H ∧
      ∀ j, (mask Y (prodM (w * a j) (v * b j))).rank ≤
        Fintype.card γ * (Fintype.card γ * L) := by
  obtain ⟨w,hw,U,hU,hu⟩ := oneWeight a ha C H extract
  obtain ⟨v,hv,V,hV,hv'⟩ := oneWeight b hb' C H extract
  let T j := ∑ i, ∑ k, cellPart C (U j) (V j) Bad p i k
  let M := Matrix.of fun x y => ∑ j, a j x * b j y
  have hp (j : ι) : pays R Y q (T j) := by
    refine pays_sum _ _ _ hq.le fun i => pays_sum _ _ _ hq.le fun k => ?_
    exact pays_smul R Y _ q _ (mul_nonneg (hU j i) (hV j k)) (localPos i k)
  have st : score R Y (∑ j, T j) ≤ 0 := by
    by_contra! hpos
    have le := rankObstruction R Y _ hR q h hq hh hb (pays_sum R Y T hq.le hp) hpos
    apply not_le_of_gt small
    refine le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have step : (mask Y (∑ j, T j)).rank ≤ (mask Y M).rank +
        Fintype.card ι * (Fintype.card γ * (Fintype.card γ * L)) := by
      have eq := remainderIdentity C Bad p (fun _ => 0) (fun _ => 0) w v a b U V hu hv'
      have z : prodM ((fun _ => 0) * w) ((fun _ => 0) * v) = 0 := by
        ext; simp [prodM]
      rw [z,zero_add] at eq
      simp only [zero_mul,zero_add] at eq
      unfold T
      rw [eq]
      refine (maskRankSum Y (mask M (prodM w v))
        (fun j => groupCell C (U j) p) (fun j => groupCell C (V j) p) Bad L low).trans ?_
      refine Nat.add_le_add ?_ le_rfl
      rw [throughMask]
      exact scaledRank w v _
    exact_mod_cast step
  rw [map_sum] at st
  refine ⟨w,v,excluded hw,excluded hv,fun j => ?_⟩
  have zero : T j = 0 := by
    ext x y
    have le := (hp j x y).trans ((single_le_sum
      (f:=fun i => score R Y (T i))
      (fun i _ => (mul_nonneg hq.le (abs_nonneg _)).trans (hp i x y)) (mem_univ j)).trans st)
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right le hq)
  unfold T at zero
  rw [groupExpand,sub_eq_zero] at zero
  have eq : prodM (w * a j) (v * b j) =
      ∑ s, ∑ t, mask (Bad s t) (prodM (groupCell C (U j) p s) (groupCell C (V j) p t)) := by
    rw [← zero]
    ext x y
    simp only [prodM,of_apply,Pi.mul_apply,hu,hv']
  rw [eq]
  simp only [map_sum]
  refine rankTotal fun s _ => rankTotal fun t _ => ?_
  rw [throughMask]
  exact (scaledRank _ _ _).trans (low _ _)
end StrictRank
