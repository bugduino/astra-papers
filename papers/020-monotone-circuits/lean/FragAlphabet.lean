import FragLetterBlocks

/-! Sharp agreement bounds in the finite-alphabet extension of Section 4.
The lower bound tests every joint law with the prescribed target-set law.
The upper bound is uniform in the labeling and in the word distribution. -/
noncomputable section
namespace Frag.Letters
open Sparse Finset Filter Real
variable {V B Ω : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {s z ε : ℝ} {w b : ℕ}

theorem alphabet_lower (wrd : V → B) (hb : 2 ≤ Fintype.card B)
    (hz : 1/(Fintype.card B:ℝ) < z) (h1 : z < 1/((Fintype.card B:ℝ)-1))
    (hw : 0 < w) (hgeo : 1 ≤ ((Fintype.card B:ℝ)-1)*geo z w)
    (hs : 0 < s) (hn : 2*w ≤ Fintype.card V) :
    let N := (Fintype.card V : ℝ)
    let q := N ^ (-s)
    ∃ μ : Law (V → B), Sparse.cap μ z ∧
      ∀ (P : Law Ω) (Y Z : Ω → Finset V),
      (∀ D, P.prob (D ∘ Y) = (μ.map (Sparse.agrees wrd)).prob D) →
      ((∀ t, (P.map Z).mass t = Frag.ber q t) →
        N^(min 0 (1-s*w))/(4*w) ≤ P.E (fun i => lost (Y i) (Z i))) ∧
      (P.E (fun i => lost (Y i) (Z i)) = 0 →
        N^(1-s*w)/(2*w) ≤ kl (P.map Z).mass (Frag.ber q) / log 2) := by
  intro N q
  have hb' : (2:ℝ) ≤ Fintype.card B := by exact_mod_cast hb
  have hp : 0 < z := lt_trans (div_pos one_pos (by linarith)) hz
  have hp' : z < 1 := h1.trans_le ((div_le_one (by linarith)).mpr (by linarith))
  obtain ⟨μ,M,hμ,hM,hsize,havoid⟩ := block_words wrd hb hp hp' hw hgeo
  refine ⟨μ,hμ,fun P Y Z hY => ?_⟩
  have ha : P.prob (avoid Y M) = 1 := (hY (avoid id M)).trans havoid
  have hn' : 1 < N := by
    unfold N
    exact_mod_cast (show 1 < Fintype.card V by omega)
  have hq : 0 < q := rpow_pos_of_pos (by linarith : 0 < N) _
  have hq' : q < 1 := rpow_lt_one_of_one_lt_of_neg hn' (neg_neg_of_pos hs)
  constructor
  · intro hZ
    have h := lower_error hq hq' P Y Z M hM ha hZ
    rw [hsize] at h
    exact (lower_scale hw hn hs).1.trans h
  · intro he
    have h := lower_entropy hq hq' hw P Y Z M hM ha he
    rw [hsize] at h
    exact (lower_scale hw hn hs).2.trans
      (div_le_div_of_nonneg_right h (log_nonneg (by norm_num)))

theorem alphabet_upper (hb : 2 ≤ b) (hz : 1/(b:ℝ) < z)
    (h1 : z < 1/((b:ℝ)-1)) (hw : 0 < w) (hgeo : 1 ≤ ((b:ℝ)-1)*geo z w)
    (hmin : ∀ j < w, ((b:ℝ)-1)*geo z j < 1)
    (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B],
      Fintype.card V = N → Fintype.card B = b →
      ∀ (wrd : V → B) (P : Law (V → B)), Sparse.cap P z →
        Upper (P.map (Sparse.agrees wrd)) ((N:ℝ)^(-s)) ((N:ℝ)^(1-s*w+ε)) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < z := lt_trans (div_pos one_pos (by linarith)) hz
  have hw' : 1 < w := by
    by_contra! h
    have hh : geo z 1 = z := by simp [geo]
    rw [show w = 1 by omega,hh,mul_comm] at hgeo
    exact (not_le_of_gt ((lt_div_iff₀ (by linarith)).mp h1)) hgeo
  have hu : 0 < w-1 := by omega
  have hd : 0 ≤ ((b:ℝ)-1)*geo z (w-1) := mul_nonneg (by linarith)
    (sum_nonneg fun _ _ => pow_nonneg hp.le _)
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (upper hu hd (hmin _ (by omega)) hs hε)
  filter_upwards [h] with N hN
  intro V B _ _ _ _ he hB wrd P hc
  have ha := alphabet_avoid P wrd hp.le hc (w-1)
  rw [hB] at ha
  have h' := hN V (show (Fintype.card V : ℝ) ≤ N by exact_mod_cast he.le) ha
  rwa [Nat.cast_sub hw,Nat.cast_one,sub_add_cancel] at h'

end Frag.Letters
