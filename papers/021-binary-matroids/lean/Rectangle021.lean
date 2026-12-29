import Core021
/-! Multiplicative reweighting on a restricted rectangle. -/
noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical Matrix
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

theorem massLoss {K : ℕ} {w : α → ℝ} (hw : w ∈ boxW α K) :
    (∑ i, (1 - w i)) ≤ (K : ℝ) := by
  have hw' : (Fintype.card α : ℝ) - K ≤ ∑ i, w i := hw.2
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith

theorem protectedScore (R Y : Matrix α α ℝ) (s t : Finset α) (h q : ℝ)
    (hh : 0 ≤ h) (hq : 0 < q)
    (hb : ∀ i j, |R i j * Y i j| ≤ h)
    (K : ℕ) (large : q + h * ((Fintype.card α : ℝ) * K + K * Fintype.card α)
      ≤ score R Y (prodM (ind s) (ind t))) (w : α → ℝ) (hw : w ∈ boxW α K)
    (v : α → ℝ) (hv : v ∈ boxW α K) :
    0 < score R Y (prodM (ind s * w) (ind t * v)) ∧
      pays R Y q (prodM (ind s * w) (ind t * v)) := by
  have nw (i : α) : 0 ≤ w i := hw.1.1 i
  have nv (j : α) : 0 ≤ v j := hv.1.1 j
  have uw (i : α) : w i ≤ 1 := hw.1.2 i
  have uv (j : α) : v j ≤ 1 := hv.1.2 j
  have each (i j : α) :
      R i j * (Y i j * (ind s i * ind t j)) -
      R i j * (Y i j * ((ind s i * w i) * (ind t j * v j))) ≤
      h * ((1 - w i) + (1 - v j)) := by
    have right : 0 ≤ h * ((1 - w i) + (1 - v j)) :=
      mul_nonneg hh (add_nonneg (sub_nonneg.mpr (uw i)) (sub_nonneg.mpr (uv j)))
    by_cases si : i ∈ s
    · by_cases tj : j ∈ t
      · simp only [ind, if_pos si, if_pos tj, one_mul]
        have wv := mul_le_one₀ (uw i) (nv j) (uv j)
        calc
          _ = R i j * Y i j * (1 - w i * v j) := by ring
          _ ≤ h * (1 - w i * v j) := mul_le_mul_of_nonneg_right
            (le_trans (le_abs_self _) (hb i j)) (sub_nonneg.mpr wv)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [uw i,uv j]) hh
      · simpa [ind,tj] using right
    · simpa [ind,si] using right
  have loss : score R Y (prodM (ind s) (ind t)) -
      score R Y (prodM (ind s * w) (ind t * v)) ≤
      h * ((Fintype.card α : ℝ) * K + K * Fintype.card α) := by
    simp only [score,LinearMap.coe_mk,AddHom.coe_mk,mask,prodM,Matrix.of_apply,
      Pi.mul_apply,← sum_sub_distrib]
    apply (sum_le_sum (s:=univ) (fun i _ =>
      sum_le_sum (s:=univ) (fun j _ => each i j))).trans
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ,nsmul_eq_mul]
    rw [mul_comm (↑K : ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (massLoss hw) (by positivity))
      (mul_le_mul_of_nonneg_left (massLoss hv) (by positivity))) hh
  have total : q ≤ score R Y (prodM (ind s * w) (ind t * v)) := by linarith
  refine ⟨hq.trans_le total, fun i j => le_trans ?_ total⟩
  apply mul_le_of_le_one_right hq.le
  change |ind s i * w i * (ind t j * v j)| ≤ 1
  by_cases si : i ∈ s
  · by_cases tj : j ∈ t
    · simp only [ind,if_pos si,if_pos tj,one_mul, abs_of_nonneg (mul_nonneg (nw i) (nv j))]
      exact mul_le_one₀ (uw i) (nv j) (uv j)
    · simp [ind,tj]
  · simp [ind,si]

/-- A factorization with one everywhere-positive summand on the rectangle. -/
def Protected (M : Matrix α α ℝ) (s t : Finset α) (ι : Type) [Fintype ι] : Prop :=
  ∃ (f g : α → ℝ) (a b : ι → α → ℝ), (∀ x ∈ s, 0 < f x) ∧ (∀ y ∈ t, 0 < g y) ∧
    (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
    ∀ x ∈ s, ∀ y ∈ t, M x y = f x * g y + ∑ j, a j x * b j y

omit [Fintype α] in
theorem normalized {M : Matrix α α ℝ} {s t : Finset α} (fact : Protected M s t ι) :
    ∃ (u v : α → ℝ) (a b : ι → α → ℝ), (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
    (Matrix.of fun x y => ind s x * ind t y + ∑ j, a j x * b j y) =
      mask M (prodM u v) := by
  obtain ⟨f,g,a,b,hf,hg,ha,hb,h⟩ := fact
  let u := fun x => if x ∈ s then (f x)⁻¹ else 0
  let v := fun y => if y ∈ t then (g y)⁻¹ else 0
  refine ⟨u,v,fun j x => a j x * u x,fun j y => b j y * v y,?_,?_,?_⟩
  · intro j x
    apply mul_nonneg (ha j x)
    unfold u
    split
    · exact (inv_pos.mpr (hf x ‹_›)).le
    · exact le_rfl
  · intro j y
    apply mul_nonneg (hb j y)
    unfold v
    split
    · exact (inv_pos.mpr (hg y ‹_›)).le
    · exact le_rfl
  ext x y
  change ind s x * ind t y + ∑ j, a j x * u x * (b j y * v y) = M x y * (u x * v y)
  by_cases hs : x ∈ s
  · by_cases ht : y ∈ t
    · rw [h _ hs _ ht,add_mul,sum_mul]
      congr 1
      · simp only [ind,u,v,if_pos hs,if_pos ht]
        rw [mul_mul_mul_comm (f x) (g y),mul_inv_cancel₀ (hf x hs).ne',mul_inv_cancel₀ (hg y ht).ne']
      · exact sum_congr rfl fun j _ => by ring
    · simp [ind,v,ht]
  · simp [ind,u,hs]


/-- The factor cost on a restricted subtable, with explicit loss under reweighting. -/
theorem rectangularCost [Nonempty α]
    (M : Matrix α α ℝ) (s t : Finset α)
    (C : β → Finset α) (H : ℕ)
    (extract : ∀ S : Finset α, H ≤ S.card → ∃ i, (C i).Nonempty ∧ C i ⊆ S)
    (R Y : Matrix α α ℝ)
    (hR : Rᵀ*R = (Fintype.card α : ℝ) • (1 : Matrix α α ℝ))
    (q h : ℝ) (hq : 0 < q) (hh : 0 ≤ h) (hb : ∀ i j, |Y i j| ≤ h)
    (hr : ∀ i j, |R i j * Y i j| ≤ h)
    (Bad : γ → γ → Matrix α α ℝ) (p : β → γ) (L : ℕ)
    (low : ∀ i j, (mask Y (Bad i j)).rank ≤ L)
    (localPos : ∀ i j, pays R Y q (prodM (ind (C i)) (ind (C j)) -
         mask (Bad (p i) (p j)) (prodM (ind (C i)) (ind (C j)))))
    (large : let K := Fintype.card ι * H
             q + h * ((Fintype.card α : ℝ) * K + K * Fintype.card α)
             ≤ score R Y (prodM (ind s) (ind t)))
    (fact : Protected M s t ι) :
    q^2 ≤ (((mask Y M).rank + Fintype.card ι *
       (Fintype.card γ * (Fintype.card γ * L)) : ℕ) : ℝ) * ((Fintype.card α : ℝ)^3 * h^2) := by
  obtain ⟨u,v,a,b,ha,hb',eq⟩ := normalized fact
  have aux := strictCost C H extract R Y hR q h hq hh hb Bad p L low localPos
    (ind s) (ind t) (protectedScore R Y s t h q hh hq hr _ large) a b ha hb'
  dsimp only at aux
  rw [eq,throughMask] at aux
  refine aux.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.add_le_add_right (scaledRank u v (mask Y M)) _
end StrictRank
