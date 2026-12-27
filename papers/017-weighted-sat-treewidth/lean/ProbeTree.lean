import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace ProbeTree
noncomputable section
open Finset
open scoped Classical



-- Abstract rank potential with uniform probes and arbitrary state space.
variable {S I : Type*} [Fintype I]

def rate (δ : ℝ) := 1-δ/2
def unitCost (r : ℕ) : ℝ := if r=0 then 0 else 2^r
def bill (x y : ℝ) : ℝ := if x=0 then 0 else max 1 y

structure RankLife (step : S → I → S) (δ : ℝ) (r : S → ℕ) : Prop where
  mono : ∀ s i, r (step s i) ≤ r s
  drop : ∀ s, 0 < r s →
    (Fintype.card I : ℝ) * δ ≤ ∑ i, (if r (step s i) < r s then (1:ℝ) else 0)

structure Potential (step : S → I → S) (δ : ℝ)
    (r : S → ℕ) (Q : S → ℝ) (B : ℝ) : Prop where
  bound : ∀ s, Q s ≤ B
  zero : ∀ s, r s = 0 → Q s = 0
  live : ∀ s, 0 < r s → 2 ≤ Q s
  cost : ∀ s,
    (∑ i, bill (Q s) (Q (step s i))) ≤ (Fintype.card I : ℝ) * rate δ * Q s

theorem unit_low {n : ℕ} (h : 0 < n) : 2 ≤ unitCost n := by
  rw [unitCost, if_neg h.ne']
  simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h

theorem unit_upper {n k : ℕ} (h : n ≤ k) : unitCost n ≤ (2:ℝ)^k := by
  unfold unitCost
  split
  · positivity
  exact pow_le_pow_right₀ (by norm_num) h

theorem step_bound {n m : ℕ} (h : m ≤ n) :
    max 1 (unitCost m) ≤ (2:ℝ)^n - (if m < n then (1:ℝ) else 0)*((2:ℝ)^n/2) := by
  have hm : max 1 (unitCost m) ≤ (2:ℝ)^m :=
    max_le (one_le_pow₀ (by norm_num)) (unit_upper (le_refl m))
  apply hm.trans
  split
  next hmn =>
    have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show m+1 ≤ n from hmn)
    rw [pow_succ] at ht
    linarith
  next => simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h

theorem rank_bill {step : S → I → S} {δ : ℝ} {r : S → ℕ}
    (life : RankLife step δ r) (s : S) :
    (∑ i, bill (unitCost (r s)) (unitCost (r (step s i)))) ≤
         (Fintype.card I : ℝ) * rate δ * unitCost (r s) := by
  by_cases hn : r s = 0
  · simp [hn, unitCost, bill]
  have hp := Nat.pos_of_ne_zero hn
  have hh : unitCost (r s) ≠ 0 := by linarith [unit_low hp]
  simp_rw [bill, if_neg hh]
  refine (sum_le_sum (s:=univ) (fun i _ => step_bound (life.mono s i))).trans ?_
  rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, unitCost, if_neg hn]
  unfold rate
  linarith [mul_le_mul_of_nonneg_right (life.drop s hp)
      (show 0 ≤ (2:ℝ)^(r s)/2 by positivity)]

theorem leaf {step : S → I → S} {δ : ℝ} {r : S → ℕ}
    (life : RankLife step δ r) {l : ℕ} (cap : ∀ s, r s ≤ l) :
    Potential step δ r (fun s => unitCost (r s)) (2^l) :=
  ⟨fun s => unit_upper (cap s), fun _ h => by simp [unitCost,h],
    fun _ h => unit_low h, rank_bill life⟩

variable {step : S → I → S} {δ : ℝ} {a b r : S → ℕ} {u v : S → ℝ} {A B : ℝ}

def joinQ (a b r : S → ℕ) (u v : S → ℝ) (l : ℕ) (s : S) :=
  if a s=0 ∧ b s=0 then unitCost (r s) else (2:ℝ)^l*(u s+v s)

theorem side (hu : Potential step δ a u A) (s : S) :
    0 ≤ u s ∧ (a s=0 ↔ u s=0) := by
  by_cases h : a s=0
  · simp [hu.zero s h,h]
  have hh := hu.live s (Nat.pos_of_ne_zero h)
  exact ⟨by linarith, iff_of_false h (by linarith)⟩

theorem bill_side (ha : RankLife step δ a) (hu : Potential step δ a u A)
    (s : S) (i : I) :
    u (step s i) ≤ bill (u s) (u (step s i)) ∧
    (0 < a s → 1 ≤ bill (u s) (u (step s i))) := by
  by_cases h : a s = 0
  · have h0 := Nat.eq_zero_of_le_zero ((ha.mono s i).trans h.le)
    simp [bill, hu.zero s h, hu.zero _ h0, h]
  have h1 := (side hu s).2.not.mp h
  simp [bill,h1]

theorem node {l : ℕ}
    (hr : RankLife step δ r) (ha : RankLife step δ a) (hb : RankLife step δ b)
    (hu : Potential step δ a u A) (hv : Potential step δ b v B)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h0 : ∀ s, r s=0 → a s=0 ∧ b s=0)
    (cap : ∀ s, a s=0 ∧ b s=0 → r s ≤ l) :
    Potential step δ r (joinQ a b r u v l) (2^l*(A+B)) := by
  have ht : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
  constructor
  · intro s
    unfold joinQ
    split
    next h =>
      exact (unit_upper (cap s h)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    next => exact mul_le_mul_of_nonneg_left (add_le_add (hu.bound s) (hv.bound s)) (by positivity)
  · intro s hs
    simp [joinQ,h0 s hs,unitCost,hs]
  · intro s hs
    unfold joinQ
    split
    next => exact unit_low hs
    next h =>
      have hd : 2 ≤ u s+v s := by
        rcases not_and_or.mp h with H|H
        · linarith [hu.live s (Nat.pos_of_ne_zero H), (side hv s).1]
        linarith [hv.live s (Nat.pos_of_ne_zero H), (side hu s).1]
      exact hd.trans (le_mul_of_one_le_left (by linarith) ht)
  · intro s
    by_cases h : a s=0 ∧ b s=0
    · have h' (i : I) : a (step s i)=0 ∧ b (step s i)=0 :=
        ⟨Nat.eq_zero_of_le_zero ((ha.mono s i).trans h.1.le),
         Nat.eq_zero_of_le_zero ((hb.mono s i).trans h.2.le)⟩
      simp only [joinQ,h,h',if_true]
      exact rank_bill hr s
    have hc (i : I) : bill (joinQ a b r u v l s) (joinQ a b r u v l (step s i)) ≤
        2^l*(bill (u s) (u (step s i))+bill (v s) (v (step s i))) := by
      have ⟨ha',ha''⟩ := bill_side ha hu s i
      have ⟨hb',hb''⟩ := bill_side hb hv s i
      have hb1 : 1 ≤ bill (u s) (u (step s i))+bill (v s) (v (step s i)) := by
        rcases not_and_or.mp h with H|H
        · linarith [ha'' (Nat.pos_of_ne_zero H), (side hv (step s i)).1]
        linarith [hb'' (Nat.pos_of_ne_zero H), (side hu (step s i)).1]
      have hB1 := le_mul_of_one_le_right (show (0:ℝ) ≤ 2^l by positivity) hb1
      unfold bill at *
      split
      · exact le_trans (by positivity) hB1
      apply max_le (ht.trans hB1)
      unfold joinQ
      split
      next h' => exact (unit_upper (cap _ h')).trans hB1
      next => exact mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by positivity)
    apply (sum_le_sum (s:=univ) (fun i _ => hc i)).trans
    rw [← mul_sum, sum_add_distrib, joinQ, if_neg h]
    apply (mul_le_mul_of_nonneg_left (add_le_add (hu.cost s) (hv.cost s))
      (show (0:ℝ) ≤ 2^l by positivity)).trans
    exact le_of_eq (by ring)

def survives (step : S → I → S) (r : S → ℕ) : ℕ → S → Prop
  | 0, _ => True
  | n+1, s => 0 < r s ∧ ∀ i, survives step r n (step s i)

theorem horizon [Nonempty I] {h : ℕ} (hu : Potential step δ r u A)
    (hd : 0 ≤ rate δ) (s : S) (hs : survives step r h s) :
    1 ≤ (rate δ)^h * max 1 (u s) := by
  induction h generalizing s with
  | zero => simp
  | succ h ih =>
    rw [survives] at hs
    have hl := hu.live s hs.1
    have hu0 : u s ≠ 0 := by linarith
    have hc := hu.cost s
    simp only [bill, if_neg hu0] at hc
    have he : (Fintype.card I : ℝ) ≤
        (rate δ)^h * ∑ i, max 1 (u (step s i)) := by
      rw [mul_sum]
      simpa using sum_le_sum (s:=univ) (fun i _ => ih _ (hs.2 i))
    have ht := he.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg hd h))
    rw [max_eq_right (by linarith : 1 ≤ u s), pow_succ]
    have hi : 0 < (Fintype.card I : ℝ) := by positivity
    by_contra! hbad
    linarith [mul_lt_mul_of_pos_left hbad hi]

theorem certificate [Nonempty I] {h : ℕ} (hu : Potential step δ r u A)
    (hd : 0 ≤ rate δ) (hA : 1 ≤ A) (s : S) (hs : survives step r h s) :
    1 ≤ (rate δ)^h * A :=
  (horizon hu hd s hs).trans
    (mul_le_mul_of_nonneg_left (max_le hA (hu.bound s)) (pow_nonneg hd _))


/-- Trees whose leaves have rank at most 2w and whose internal charges are
at most w. The index D is a height budget. -/
inductive TreeOK (step : S → I → S) (δ : ℝ) (w : ℕ) : (S → ℕ) → ℕ → Prop where
  | tip {r : S → ℕ} (D : ℕ) (life : RankLife step δ r)
      (cap : ∀ s, r s ≤ 2*w) : TreeOK step δ w r D
  | branch {r a b : S → ℕ} {D : ℕ}
      (life : RankLife step δ r) (zero : ∀ s, r s = 0 → a s = 0 ∧ b s = 0)
      (cap : ∀ s, a s = 0 ∧ b s = 0 → r s ≤ w)
      (left : TreeOK step δ w a D) (right : TreeOK step δ w b D) :
      TreeOK step δ w r (D+1)

theorem TreeOK.life {w D : ℕ} (t : TreeOK step δ w r D) : RankLife step δ r := by
  cases t with
  | tip _ h _ => exact h
  | branch h _ _ _ _ => exact h

def budget (w D : ℕ) : ℝ := 2^(2*w+(w+1)*D)

theorem budget_one (w D : ℕ) : 1 ≤ budget w D :=
  one_le_pow₀ (by norm_num)

theorem TreeOK.witness {w D : ℕ} (t : TreeOK step δ w r D) :
    ∃ Q, Potential step δ r Q (budget w D) := by
  induction t with
  | @tip r D life cap =>
    have hp := leaf life cap
    have hle : (2:ℝ)^(2*w) ≤ budget w D := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    exact ⟨fun s => unitCost (r s),fun s => (hp.bound s).trans hle,hp.zero,hp.live,hp.cost⟩
  | @branch r a b D life zero cap left right ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    have hh := node life left.life right.life hu hv (budget_one _ _) (budget_one _ _) zero cap
    have eq : budget w (D+1) = 2^w * (budget w D + budget w D) := by
      unfold budget
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, pow_add, pow_succ]
      ring
    rw [eq]
    exact ⟨_,hh⟩

theorem width_certificate [Nonempty I] {w D H : ℕ} (t : TreeOK step δ w r D)
    (hd : 0 ≤ rate δ) (s : S) (hs : survives step r H s) :
    1 ≤ (1-δ/2)^H * (2:ℝ)^(2*w+(w+1)*D) := by
  obtain ⟨_,hp⟩ := t.witness
  exact certificate hp hd (budget_one _ _) s hs

end
end ProbeTree
