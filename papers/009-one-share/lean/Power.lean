import HardFormula

namespace Astra.Share
noncomputable section
open Classical Finset CNF Rate
variable {L m n c r k : ℕ}

lemma inhabited_level (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    {μ : ℝ} (pμ : 1 < μ) (room : μ ≤ 2^((L-need L c)+(4*L-n)))
    {h} (hs : Supports (flagged L) h) (ne : (solutions F).Nonempty) :
    ∃ x, mass (flagged L) h x = μ := by
  obtain ⟨v,hv⟩ := ne
  obtain ⟨x,hx,_⟩ := (solutions_iff F v).mp hv
  obtain ⟨_,hr⟩ := expose_at F hn hc hs 0 1 (by simp) x hx (by simp [form])
  obtain ⟨_,_,til⟩ := tilt (binary_flagged L) hs pμ
  obtain ⟨z,_,e⟩ := til _ (rich_ray (binary_flagged L) hs
    (μ:=μ) (x:= (1:ℝ) • priority F hn hc + extend (active hn) 0)
    (room.trans hr) (t:=1) zero_le_one)
  exact ⟨_,e⟩

lemma grow (hr : 1 ≤ r) (ha : width L ≤ r*width m)
    (hv : width (4*L) ≤ r*width (4*m)) (c : ℕ) : need L c ≤ r*need m c := by
  unfold need front stride
  calc
    _ ≤ r*width m+r*width m + c*(3*(r+r*width (4*m))) := by gcongr
    _ = _ := by ring

/-- A range of *individual* promises for the unchanged language of Study 008. -/
theorem one_share (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ L r : ℕ, 1 ≤ r → r*m ≤ L →
      width L ≤ r*width m → width (4*L) ≤ r*width (4*m) →
      ∀ μ : ℝ, 1 < μ → μ ≤ 2^((L-r*m)+(4*L-4*m)) →
      ∀ h, Supports (flagged L) h →
        (∃ x, mass (flagged L) h x = μ) ∧
        ∀ q B g, Positive _ q B → g ∈ B →
          Fits (flagged L) g (fun x => mass (flagged L) h x = μ) →
          (5*(m:ℝ)+1)^(alpha-ε) ≤ q := by
  obtain ⟨m₀,hm₀⟩ := hard_formula ε hε
  refine ⟨m₀,fun m hm L r hr hL ha hv μ pμ room h hs => ?_⟩
  obtain ⟨k,c,hk,hc,F,req⟩ := hm₀ m hm
  have hn : 4*m ≤ 4*L := Nat.mul_le_mul_left _
    ((Nat.le_mul_of_pos_left m hr).trans hL)
  have hc' := (grow hr ha hv c).trans (Nat.mul_le_mul_left _ hc)
  have big : μ ≤ 2^((L-need L c)+(4*L-4*m)) :=
    room.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨inhabited_level F hn (hc'.trans hL) pμ big hs req.1,fun q B g p ho ok => ?_⟩
  exact hk.trans (Nat.cast_le.mpr (transfer F hn (hc'.trans hL) pμ big hs p ho ok req))

lemma polynomial_width (hr : 1 ≤ r) (hu : L ≤ m^r) :
    width L ≤ r*width m := by
  by_cases h : L = 0
  · simp [width,h]
  rw [width,if_neg h]
  apply Nat.log_lt_of_lt_pow h
  rw [mul_comm r,pow_mul]
  exact hu.trans_lt (Nat.pow_lt_pow_left (width_ok m) (by omega))

/-- The gap d from the exponent N is the size available for encoding.
A fixed polynomial relation L ≤ m^r costs only a constant factor. -/
theorem dyadic (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ L r d : ℕ, 1 ≤ r → r*m ≤ L → L ≤ m^r →
      (r+4)*m + 1 ≤ d → d ≤ 5*L →
      ∀ h, Supports (flagged L) h →
        (∃ x, mass (flagged L) h x = 2^(5*L+1-d)) ∧
        ∀ q B g, Positive _ q B → g ∈ B →
          Fits (flagged L) g (fun x => mass (flagged L) h x = 2^(5*L+1-d)) →
          (5*(m:ℝ)+1)^(alpha-ε) ≤ q := by
  obtain ⟨m₀,hm₀⟩ := one_share ε hε
  refine ⟨m₀,fun m hm L r d hr hl hu hd hd' => ?_⟩
  have hv : 4*L ≤ (4*m)^r := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _) hu
  refine hm₀ m hm L r hr hl (polynomial_width hr hu) (polynomial_width hr hv) _
    (one_lt_pow₀ (by norm_num) (by omega)) (pow_le_pow_right₀ (by norm_num) ?_)
  rw [add_mul] at hd
  omega

end
end Astra.Share
