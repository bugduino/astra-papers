import DepthFromFrame
import IndexJoint

/-! The restoration and the switch with the rounding used in the
communication and triangle arguments, uniformly in n and b. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real Lifting Filter
open scoped Classical

theorem from_frames : FromFrames := by
  intro D a ξ ν τ K hD ha ha' _ hξ _ _ hν _ _ hf
  have hd : 0 < D := by linarith
  have hα : 0 < a/192 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (D/(a/192*12))
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  rw [div_lt_iff₀ (by positivity),mul_comm] at hk
  let c := a/((k:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (D*100/c)
  have hH0 : 0 < H := by exact_mod_cast (show (0:ℝ) < H from lt_trans (by positivity) hH)
  rw [div_lt_iff₀ hc,mul_comm (H:ℝ)] at hH
  have hu := space_uniform hD hα (by norm_num : (0:ℝ) < 1/16) le_rfl
  have hh := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hg := tendsto_rpow_atTop hα
  filter_upwards [hh.eventually hf, hh.eventually hu,
    hh.eventually (hg.eventually (eventually_ge_atTop 128)),
    hh.eventually (hg.eventually (eventually_ge_atTop ((K:ℝ)+H))),
    hh.eventually (hg.eventually (eventually_ge_atTop ((k:ℝ)+1))),
    hh.eventually ((tendsto_rpow_atTop hc).eventually (eventually_ge_atTop 2)),
    eventually_gt_atTop 1] with m hframe hs hx hKH hkl hr hm n b hn hnm hb hb' B _ _ hB
  haveI : NeZero m := ⟨by omega⟩
  letI : DecidableEq B := Classical.decEq B
  subst b
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hmn : (m:ℝ) ≤ ↑(n*m) := by exact_mod_cast Nat.le_mul_of_pos_left m hn
  have h := hframe (Fin n × Fin m) B _ (by simp) hmn hnm hb hb'
  have hc' := hs _ hmn hnm
  have hlog := (log_le_log (zero_lt_one.trans hm') hmn).trans hc'.logs.2
  have hs' := scale_of_frame h hm' (M:=Fin m) (by simp) hc'.hn (by simp) hnm
    ha ha' hξ hν rfl hx hKH hc'.logs.2 hlog hkl hk.le hr hH.le hH0
  obtain ⟨hrest,hsw⟩ := hs'.transport hk0
  exact ⟨hrest,fun w _ _ => hsw w⟩

lemma empty_queries {B A : Type} [Fintype B] [Nonempty B]
    {R : (Fin 0 → B) → A → Prop} (ht : ∀ w, ∃ a, R w a) : dq ht = 0 := by
  obtain ⟨a,ha⟩ := ht (fun i => Fin.elim0 i)
  have hc : Correct R (.answer a) := by
    intro w
    have hh : w = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    rw [hh]
    exact ha
  exact Nat.eq_zero_of_le_zero (query_le ht hc)

/-- Binary index lifting (Theorem 6.1), in bits. -/
theorem binary_depth {D ε : ℝ} (hd : 1 ≤ D) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ n : ℕ, (n:ℝ) ≤ (m:ℝ)^D →
      ∀ {A : Type} {R : (Fin n → Bool) → A → Prop} (ht : ∀ w, ∃ a, R w a),
        (1-ε) * dq ht * logb 2 m ≤ dc (Fin m) ht ∧
        dc (Fin m) ht ≤ (Nat.clog 2 m + 1) * dq ht := by
  obtain ⟨τ,hτ,hh⟩ := (joint_from_frames from_frames) D ε hd he
  have hg := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hh,hg.eventually ((tendsto_rpow_atTop hτ).eventually
    (eventually_ge_atTop 2))] with m h hm _ n hn A R ht
  refine ⟨?_,by simpa using binary_upper (Fin m) ht⟩
  cases n with
  | zero => simp [empty_queries ht]
  | succ n =>
    have hb : ((2:ℕ):ℝ) ≤ (m:ℝ)^τ := by simpa using hm
    exact ((h (n+1) 2 (by omega) hn le_rfl hb).2 Bool A Fintype.card_bool ht).1

end Comparison.Depth
