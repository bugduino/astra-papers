import SparsePrefix
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The two bounds of equation (cheap-law), including explicit joint laws. -/
noncomputable section
namespace Sparse
open Finset Real
variable {Ω V : Type*} [Fintype V] [LinearOrder V]
  (P : Law Ω) (S : Ω → Finset V) {q : ℝ}

theorem log_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (1-q)*log a + q*log b ≤ log ((1-q)*a + q*b) :=
  strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)
    (sub_nonneg.mpr h1) hq (by ring)

theorem log_cost (hq : 0 < q) (h1 : q ≤ 1/2) :
    -log (1-q) ≤ 2*q*log 2 := by
  have hh := log_mix (a := 1) (b := 1/2) (q := 2*q)
    (by norm_num) (by norm_num) (by positivity) (by linarith)
  rw [show (1-2*q)*1 + 2*q*(1/2) = 1-q by ring, log_div one_ne_zero (by norm_num),log_one] at hh
  linarith

omit [Fintype V] in
theorem log_target (hq : 0 < q) (h1 : q ≤ 1/2) (B : Finset V)
    (v : V) (F : Finset V → ℝ) (hf : ∀ t, 0 < F t) (s t : Finset V) :
    flip (target P S q false B v s) v (fun z => log (F z)) t ≤
      log (flip q v F t) + 2*q*log 2 * (if bad P S q B v s then 1 else 0) := by
  have hq1 : q < 1 := by linarith
  by_cases h : bad P S q B v s
  · simp only [target,h,if_true,Bool.false_eq_true,if_false,flip,sub_zero,one_mul,
      zero_mul,add_zero,mul_one]
    have hpos := sub_pos.mpr hq1
    have hh := log_le_log (mul_pos hpos (hf t))
      (le_add_of_nonneg_right (a := (1-q)*F t) (mul_pos hq (hf (insert v t))).le)
    rw [log_mul hpos.ne' (hf t).ne'] at hh
    linarith [log_cost hq h1]
  · simp only [target,if_neg h,mul_zero,add_zero]
    exact log_mix (hf _) (hf _) hq.le hq1.le

/-- Sum over positions of the probability of a low-probability prefix. -/
def budget (q : ℝ) (B : Finset V) :=
  ∑ v ∈ B, badProb P S q (B.filter (· < v)) v

omit [Fintype V] in
theorem budget_insert (q : ℝ) (B : Finset V) (v : V) (hv : ∀ i ∈ B, i < v) :
    budget P S q (insert v B) = badProb P S q B v + budget P S q B := by
  unfold budget
  have hnv : v ∉ B := fun h => (lt_irrefl _) (hv v h)
  rw [sum_insert hnv,filter_insert,if_neg (lt_irrefl v),filter_eq_self.mpr hv]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [filter_insert,if_neg (not_lt.mpr (hv i hi).le)]

/-- Exact product branch, or contained branch with controlled log-tests. -/
def Test (q : ℝ) (B : Finset V) (e : Bool) (K : Finset V → Law (Finset V)) : Prop :=
  if e then ∀ F, P.E (fun i => (K (S i ∩ B)).E F) = ref q B F
  else ∀ F : Finset V → ℝ, (∀ t, 0 < F t) →
    P.E (fun i => (K (S i ∩ B)).E (fun t => log (F t))) ≤
      log (ref q B F) + 2*q*log 2 * budget P S q B

theorem sequential (hq : 0 < q) (hq' : q ≤ 1/2) (e : Bool) (B : Finset V) :
    ∃ K : Finset V → Law (Finset V), Test P S q B e K ∧
      P.E (fun i => (K (S i ∩ B)).E (lost (S i))) ≤
        (if e then q else 0) * budget P S q B := by
  induction B using Finset.induction_on_max with
  | h0 =>
    refine ⟨fun _ => Law.point ∅, ?_, ?_⟩
    · have h (F : Finset V → ℝ) : ref q ∅ F = F ∅ := by
        simp [ref, ← sum_mul,Frag.ber_sum]
      cases e <;> simp [Test,Law.point,h,budget,P.const]
    · simp [Law.point,lost,budget,P.const]
  | step v B hv ih =>
    obtain ⟨K,hK,hlost⟩ := ih
    have h1 : q < 1 := by linarith
    have hnv : v ∉ B := fun h => (lt_irrefl _) (hv v h)
    refine ⟨extend P S hq h1.le e B v K, ?_, ?_⟩
    · cases e with
      | true =>
        simp only [Test,if_true] at hK ⊢
        intro F
        rw [extend_mean,ref_insert q hq B v hnv]
        simpa [target] using hK (flip q v F)
      | false =>
        simp only [Test,Bool.false_eq_true,if_false] at hK ⊢
        intro F hf
        rw [extend_mean,ref_insert q hq B v hnv,budget_insert P S q B v hv]
        have hpos : ∀ t, 0 < flip q v F t := fun t =>
          add_pos (mul_pos (sub_pos.mpr h1) (hf t)) (mul_pos hq (hf _))
        calc
          _ ≤ P.E (fun i => (K (S i ∩ B)).E (fun t =>
              log (flip q v F t) + 2*q*log 2 * (if bad P S q B v (S i ∩ B) then 1 else 0))) :=
            P.mono fun i => Law.mono _ (log_target P S hq hq' B v F hf _)
          _ = P.E (fun i => (K (S i ∩ B)).E (fun t => log (flip q v F t))) +
                2*q*log 2 * badProb P S q B v := by
              simp only [Law.add,Law.const,Law.mul,badProb]
          _ ≤ _ := by linarith [hK _ hpos]
    · refine le_trans (P.mono (fun i => extend_lost P S hq h1.le e B v K (S i))) ?_
      rw [P.add,P.mul,budget_insert P S q B v hv,mul_add,add_comm]
      unfold badProb
      exact add_le_add le_rfl hlost

/-- A coupling on an existing probability space and a fresh random subset,
with the original outcome kept as the first coordinate. -/
def joint (K : Finset V → Law (Finset V)) : Law (Ω × Finset V) :=
  P.bind fun i => (K (S i)).map fun t => (i,t)

omit [Fintype V] [LinearOrder V] in
theorem joint_fst (K : Finset V → Law (Finset V)) (F : Ω → ℝ) :
    (joint P S K).E (fun i => F i.1) = P.E F :=
  P.congr fun i => (K (S i)).const (F i)

/-- The probability and entropy objectives of Section 4, with error,
marginal and containment all imposed on actual finite laws. -/
structure Cheap (Y : Ω → Finset V) (q err : ℝ) where
  Z : Law (Ω × Finset V)
  X : Law (Ω × Finset V)
  Z_fst : ∀ F : Ω → ℝ, Z.E (fun i => F i.1) = P.E F
  X_fst : ∀ F : Ω → ℝ, X.E (fun i => F i.1) = P.E F
  exact_product : ∀ t, (Z.map Prod.snd).mass t = Frag.ber q t
  inclusion_error : Z.E (fun i => lost (Y i.1) i.2) ≤ err
  contained : X.E (fun i => lost (Y i.1) i.2) = 0
  entropy_bits : kl (X.map Prod.snd).mass (Frag.ber q) / log 2 ≤ 2 * err

theorem joint_error (Y : Ω → Finset V) (hY : ∀ i, S i ⊆ Y i)
    (K : Finset V → Law (Finset V)) :
    (joint P S K).E (fun i => lost (Y i.1) i.2) ≤
      P.E (fun i => (K (S i ∩ univ)).E (lost (S i))) := by
  simp only [inter_univ]
  refine P.mono fun i => (K (S i)).mono fun t => ?_
  change lost (Y i) t ≤ lost (S i) t
  unfold lost
  by_cases ht : t ⊆ S i
  · simp [ht,ht.trans (hY i)]
  · rw [if_neg ht]; split <;> norm_num

/-- Sequential sampling step, with an arbitrary source beneath Y. -/
theorem cheap_law (Y : Ω → Finset V) (hY : ∀ i, S i ⊆ Y i)
    (hq : 0 < q) (hq' : q ≤ 1/2) :
    Nonempty (Cheap P Y q (q * budget P S q univ)) := by
  obtain ⟨Z,hZ,eZ⟩ := sequential P S hq hq' true univ
  obtain ⟨X,hX,eX⟩ := sequential P S hq hq' false univ
  refine ⟨⟨joint P S Z,joint P S X,joint_fst P S Z,joint_fst P S X,?_,?_,?_,?_⟩⟩
  · intro t
    simp only [Test,if_true] at hZ
    have h := hZ (fun s => if s = t then 1 else 0)
    simp only [ref,inter_univ,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq'] at h
    unfold Law.mass Law.prob Law.map joint Law.bind Law.point
    refine Eq.trans (P.congr fun i => (Z (S i)).congr fun s => ?_) h
    by_cases hst : s = t <;> simp [hst,Law.point]
  · exact (joint_error P S Y hY Z).trans eZ
  · refine le_antisymm ((joint_error P S Y hY X).trans ?_) ?_
    · simpa using eX
    · apply Law.nn
      intro i; unfold lost; split <;> norm_num
  · have h1 : q < 1 := by linarith
    have hpos (t : Finset V) : 0 < Frag.ber q t :=
      mul_pos (pow_pos hq _) (pow_pos (sub_pos.mpr h1) _)
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    apply kl_test _ _ hpos (Frag.ber_sum q V)
    intro F hf
    simp only [Test,Bool.false_eq_true,if_false] at hX
    have h := hX F hf
    simp only [ref,inter_univ] at h
    rw [show 2*(q * budget P S q univ)*log 2 = 2*q*log 2*budget P S q univ by ring]
    exact h

end Sparse
