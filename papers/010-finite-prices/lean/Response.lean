import CompilePrices
import Rare
import Projection

namespace Astra.Finite
noncomputable section
open Classical Finset Real
variable {J I X : Type}

def part (ix : I → J) (f : X → Line J) (x : X) (i : I) := f x (some (ix i))
def crop (ix : I → J) (g : Gate (Option J) X) : Gate I X where
  u := part ix g.u
  z := part ix g.z
  branch x := by
    rcases g.branch x with e|e
    · exact .inl (funext fun i => by simp [part,e])
    · exact .inr (funext fun i => by simp [part,e])

variable {l : Tape (Option J) X} {f : X → Line J}

lemma Wire.part (ix : I → J) (hf : Wire l f) : Wire (l.map (crop ix)) (Finite.part ix f) := by
  induction hf with
  | fixed v => exact .fixed (fun i => v (some (ix i)))
  | @read g hg => exact Wire.read (g:=crop ix g) (List.mem_map.mpr ⟨g,hg,rfl⟩)
  | add _ _ h1 h2 => exact h1.add h2
  | sub _ _ h1 h2 => exact h1.sub h2
  | scale c _ h1 => exact h1.scale c

lemma Ordered.part (ix : I → J) (h : Ordered l) : Ordered (l.map (crop ix)) := by
  induction h with
  | nil => exact .nil
  | @next b a _ v ih =>
    rw [List.map_append,List.map_singleton]
    exact .next ih (v.part ix)


variable [Fintype J]

def Success (F : Finset (V J)) (r : Fn J) (K : ℝ) (p : V J) :=
  partition F (prices p) / K ≤ r (prices p) ∧ r (prices p) ≤ K * partition F (prices p)

lemma polynomial_prices {F : Finset (V J)} (hb : Binary F) {v} (hv : v ∈ F) (p : V J) :
    weight v (prices p) = exp (form v p * log 2) := by
  change weight _ (zoom (fun i => p i * log 2)) = _
  rw [weight_exp hb hv]
  simp [form,sum_mul,mul_assoc]

lemma partition_close {F : Finset (V J)} (hb : Binary F) {r : Fn J}
    {h : Fn J} (hs : Supports F h) {K : ℝ} (hk : 1 ≤ K) {p : V J}
    (ok : Success F r K p) :
    |lg (r (prices p)) - h p| ≤ lg K + lg F.card := by
  have hp := lt_of_lt_of_le zero_lt_one hk
  have hfc : (1:ℝ) ≤ F.card := by exact_mod_cast card_pos.mpr hs.ne
  have hc := zero_lt_one.trans_le hfc
  obtain ⟨le,w,hw,e⟩ := hs p
  let z := exp (h p * log 2)
  have hlo : z ≤ partition F (prices p) := by
    unfold z
    rw [← e,← polynomial_prices hb hw]
    apply single_le_sum (f:=fun v => weight v (prices p)) _ hw
    intro v hv
    dsimp only
    rw [polynomial_prices hb hv]
    exact (exp_pos _).le
  have hhi : partition F (prices p) ≤ F.card * z := by
    unfold partition
    have hu := F.sum_le_card_nsmul (fun v => weight v (prices p)) z
      (fun v hv => by
        dsimp only
        rw [polynomial_prices hb hv]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le v hv) lp.le))
    simpa [nsmul_eq_mul] using hu
  have lo := (div_le_div_of_nonneg_right hlo hp.le).trans ok.1
  have hi := ok.2.trans (mul_le_mul_of_nonneg_left hhi hp.le)
  have hpz : 0 < z := exp_pos _
  have a := log_le_log (div_pos hpz hp) lo
  have b := log_le_log ((div_pos hpz hp).trans_le lo) hi
  rw [log_div hpz.ne' hp.ne',show log z = _ from log_exp (h p * log 2)] at a
  rw [log_mul hp.ne' (mul_pos hc hpz).ne',log_mul hc.ne' hpz.ne',
    show log z = _ from log_exp (h p * log 2)] at b
  unfold lg
  rw [← add_div,div_sub' lp.ne',abs_div,abs_of_pos lp]
  exact (div_le_div_iff_of_pos_right lp).mpr
    (abs_le.mpr ⟨by linarith [log_nonneg hfc],by linarith⟩)

lemma success_line {F : Finset (V J)} (hb : Binary F) {r : Fn J}
    {h : Fn J} (hs : Supports F h) {K : ℝ} (hk : 1 ≤ K) {p : V J}
    (ok : Success F r K p) {n : ℕ} {a : Family J} (tr : Tracks n r a) :
    |value (a p) p - h p| ≤ 2^n + lg K + lg F.card := by
  rw [add_assoc]
  have e := tr.err p
  rw [abs_sub_comm] at e
  exact (abs_sub_le _ _ _).trans (add_le_add e (partition_close hb hs hk ok))

end
end Astra.Finite
