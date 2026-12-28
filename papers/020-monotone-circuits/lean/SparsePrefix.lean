import SparseLaw
import FragBasic

/-! Exact finite construction of the sequential coupling in Section 4.
For each prefix, generate a fresh coin conditionally on the observed bit.
The retained sample and the exact product sample can use the same coin. -/
noncomputable section
namespace Sparse
open Finset Real
variable {Ω V : Type*} [Fintype V] [DecidableEq V]
  (P : Law Ω) (S : Ω → Finset V) (q : ℝ)

/-- The averaging operator for one independent Bernoulli coordinate. -/
def flip (q : ℝ) (v : V) (F : Finset V → ℝ) (t : Finset V) : ℝ :=
  (1-q)*F t + q*F (insert v t)

/-- Product sample restricted to a set of positions. -/
def ref (q : ℝ) (B : Finset V) (F : Finset V → ℝ) :=
  ∑ z : Finset V, Frag.ber q z * F (z ∩ B)

theorem ref_insert (hq : 0 < q) (B : Finset V) (v : V) (hv : v ∉ B)
    (F : Finset V → ℝ) :
    ref q (insert v B) F = ref q B (flip q v F) := by
  let G := fun z : Finset V => F (insert v (z ∩ B)) - F (z ∩ B)
  have he (z : Finset V) : G (z ∪ {v}) = G z := by
    have h : (z ∪ {v}) ∩ B = z ∩ B := by
      ext i
      by_cases hi : i = v <;> simp [hi,hv]
    simp only [G,h]
  have h := Frag.plant hq {v} G
  simp only [he] at h

  calc
    _ = ref q B F + q * (∑ U, Frag.ber q U * (Frag.like q {v} U * G U)) := by
      unfold ref
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      unfold Frag.like G
      by_cases hvz : v ∈ z
      · have hh : z ∩ insert v B = insert v (z ∩ B) := by
          ext i
          by_cases hi : i = v <;> simp [hi,hvz]
        rw [hh,if_pos (singleton_subset_iff.mpr hvz),card_singleton,pow_one]
        field_simp
        ring
      · have hh : z ∩ insert v B = z ∩ B := by
          ext i
          by_cases hi : i = v <;> simp [hi,hvz]
        simp [hh,hvz]
    _ = _ := by
      rw [← h]
      unfold ref
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold G flip; ring

def prefixMass (B t : Finset V) := P.E fun i => if S i ∩ B = t then 1 else 0
def hitMass (B : Finset V) (v : V) (t : Finset V) :=
  P.E fun i => if S i ∩ B = t ∧ v ∈ S i then 1 else 0

def bad (B : Finset V) (v : V) (t : Finset V) : Prop :=
  hitMass P S B v t < q * prefixMass P S B t

instance badDec (B : Finset V) (v : V) (t : Finset V) :
    Decidable (bad P S q B v t) := by unfold bad; infer_instance

def badProb (B : Finset V) (v : V) : ℝ :=
  P.E fun i => if bad P S q B v (S i ∩ B) then 1 else 0

def rate (exactSample : Bool) (B : Finset V) (v : V) (s : Finset V) : ℝ :=
  if bad P S q B v (s ∩ B) then (if exactSample then q else 0)
  else if v ∈ s then q * prefixMass P S B (s ∩ B) / hitMass P S B v (s ∩ B) else 0

def target (exactSample : Bool) (B : Finset V) (v : V) (t : Finset V) :=
  if bad P S q B v t then (if exactSample then q else 0) else q

omit [Fintype V] in
theorem prefix_nn (B t : Finset V) : 0 ≤ prefixMass P S B t := by
  apply P.nn
  intro i
  split <;> norm_num

omit [Fintype V] in
theorem rate_bounds (hq : 0 < q) (hq' : q ≤ 1) (e : Bool)
    (B : Finset V) (v : V) (s : Finset V) :
    0 ≤ rate P S q e B v s ∧ rate P S q e B v s ≤ 1 := by
  unfold rate
  split
  · cases e <;> simp [hq.le,hq']
  · rename_i h
    have hb : q * prefixMass P S B (s ∩ B) ≤ hitMass P S B v (s ∩ B) :=
      le_of_not_gt h
    have hn := mul_nonneg hq.le (prefix_nn P S B (s ∩ B))
    split
    · refine ⟨div_nonneg hn (hn.trans hb), ?_⟩
      rcases (hn.trans hb).eq_or_lt with hz | hp
      · rw [← hz, div_zero]; norm_num
      · exact (div_le_iff₀ hp).mpr (by rwa [one_mul])
    · norm_num

/-- After conditioning on the prefix the coin has the intended probability,
including at zero-mass prefixes. -/
theorem conditional_rate (hq : 0 < q) (e : Bool) (B : Finset V) (v : V)
    (F : Finset V → ℝ) :
    P.E (fun i => rate P S q e B v (S i) * F (S i ∩ B)) =
    P.E (fun i => target P S q e B v (S i ∩ B) * F (S i ∩ B)) := by
  refine (P.fiber (fun i => S i ∩ B) (fun t i => rate P S q e B v (S i) * F t)).trans ?_
  rw [P.fiber (fun i => S i ∩ B) (fun t _ => target P S q e B v t * F t)]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : bad P S q B v t
  · exact P.congr fun i => by by_cases ht : S i ∩ B = t <;> simp [ht,rate,target,h]
  let a := q * prefixMass P S B t
  let b := hitMass P S B v t
  have hb : a ≤ b := le_of_not_gt h
  have ha : 0 ≤ a := mul_nonneg hq.le (prefix_nn P S B t)
  have eq : a/b * b = a := by
    rcases (ha.trans hb).eq_or_lt with hz | hp
    · rw [← hz, mul_zero]; exact le_antisymm ha (hb.trans hz.ge)
    · exact div_mul_cancel₀ _ hp.ne'
  calc
    _ = (a/b * F t) * b := by
      unfold b hitMass
      rw [← P.mul]
      apply P.congr
      intro i
      by_cases ht : S i ∩ B = t <;> by_cases hv : v ∈ S i <;>
        simp [ht,hv,h,rate,a,b,hitMass]
    _ = (q * F t) * prefixMass P S B t := by
      rw [mul_right_comm,eq]
      unfold a
      ring
    _ = _ := by
      unfold prefixMass
      rw [← P.mul]
      exact P.congr fun i => by simp [target,h,mul_ite]

variable {q}

def extend (hq : 0 < q) (hq' : q ≤ 1) (e : Bool)
    (B : Finset V) (v : V) (K : Finset V → Law (Finset V)) (s : Finset V) : Law (Finset V) :=
  Law.mix (rate P S q e B v s)
    (rate_bounds P S q hq hq' e B v s).1 (rate_bounds P S q hq hq' e B v s).2
    (K (s ∩ B)) ((K (s ∩ B)).map (insert v))

omit [Fintype V] in
theorem extend_eval (hq : 0 < q) (hq' : q ≤ 1) (e : Bool)
    (B : Finset V) (v : V) (K : Finset V → Law (Finset V)) (s : Finset V)
    (F : Finset V → ℝ) :
    (extend P S hq hq' e B v K (s ∩ insert v B)).E F =
      (K (s ∩ B)).E F + rate P S q e B v s *
      ((K (s ∩ B)).E (fun t => F (insert v t)) - (K (s ∩ B)).E F) := by
  have he : s ∩ insert v B ∩ B = s ∩ B := by ext; simp; tauto
  have hr : rate P S q e B v (s ∩ insert v B) = rate P S q e B v s := by
    simp [rate,he]
  change (1 - rate P S q e B v (s ∩ insert v B)) * (K _).E F +
    rate P S q e B v (s ∩ insert v B) * (K _).E (fun t => F (insert v t)) = _
  rw [hr,he]
  ring

theorem extend_mean (hq : 0 < q) (hq' : q ≤ 1) (e : Bool)
    (B : Finset V) (v : V) (K : Finset V → Law (Finset V)) (F : Finset V → ℝ) :
    P.E (fun i => (extend P S hq hq' e B v K (S i ∩ insert v B)).E F) =
      P.E (fun i => (K (S i ∩ B)).E (flip (target P S q e B v (S i ∩ B)) v F)) := by
  simp only [extend_eval,P.add]
  rw [conditional_rate P S q hq e B v (fun t => (K t).E (fun z => F (insert v z)) - (K t).E F),
      ← P.add]
  apply P.congr
  intro i
  have he (r : ℝ) : flip r v F = (fun t => (1-r)*F t + r*F (insert v t)) := rfl
  simp only [he,Law.add,Law.mul]
  ring

def lost (s t : Finset V) : ℝ := if t ⊆ s then 0 else 1

omit [Fintype V] in
theorem extend_lost (hq : 0 < q) (hq' : q ≤ 1) (e : Bool)
    (B : Finset V) (v : V) (K : Finset V → Law (Finset V)) (s : Finset V) :
    (extend P S hq hq' e B v K (s ∩ insert v B)).E (lost s) ≤
      (K (s ∩ B)).E (lost s) + (if e then q else 0) *
        (if bad P S q B v (s ∩ B) then 1 else 0) := by
  rw [extend_eval]
  apply add_le_add le_rfl
  by_cases hv : v ∈ s
  · have hh : (fun t => lost s (insert v t)) = lost s := by
      funext t
      simp [lost,insert_subset_iff,hv]
    rw [hh,sub_self,mul_zero]
    split <;> split <;> positivity
  · unfold rate
    simp only [if_neg hv]
    split
    · have h : (K (s ∩ B)).E (fun t => lost s (insert v t)) ≤ 1 := by
        refine le_trans ((K _).mono (g := fun _ => 1) ?_) ((K _).const _).le
        intro t; unfold lost; split <;> norm_num
      have hh : 0 ≤ (K (s ∩ B)).E (lost s) := by
        apply Law.nn
        intro t; unfold lost; split <;> norm_num
      apply mul_le_mul_of_nonneg_left (by linarith)
      split <;> positivity
    · simp

end Sparse
