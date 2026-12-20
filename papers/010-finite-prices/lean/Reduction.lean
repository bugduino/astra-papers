import Pinned10
import Tails
namespace Astra.Finite
noncomputable section
open Classical Finset Real
variable {J I D C P : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype P]
    [Fintype C] {m d g c k h r ell n B R H a : ℕ}

lemma binary_count {F : Finset (V J)} (hb : Binary F) :
    F.card ≤ 2^Fintype.card J := by
  let f (v : V J) (i : J) : Bool := decide (v i = 1)
  have he (v) (hv : v ∈ F) : word (f v) = v := by
    funext j
    rcases hb v hv j with e|e <;> simp [word,f,e]
  have hi : Set.InjOn f (↑F) :=
    fun v hv w hw eq => (he v hv).symm.trans ((congrArg word eq).trans (he w hw))
  have := card_le_univ (F.image f)
  rwa [card_image_of_injOn hi,Fintype.card_fun,Fintype.card_bool] at this

lemma lg_pow {x : ℝ} (p : 0 < x) (h : x ≤ 2^n) : lg x ≤ n := by
  rw [lg,div_le_iff₀ lp,← log_pow]
  exact log_le_log p h

def tolerance (B : ℕ) := (2:ℝ)^(2^B:ℕ)
lemma error_cap {F : Finset (V J)} (hb : Binary F) (ne : F.Nonempty)
    {K : ℝ} (hk : 1 ≤ K) (hK : K ≤ tolerance B) (size : n ≤ B)
    (len : Fintype.card J ≤ B) :
    2^n + lg K + lg F.card ≤ precision B := by
  have hc : (F.card:ℝ) ≤ 2^Fintype.card J := by exact_mod_cast binary_count hb
  have f := lg_pow (by exact_mod_cast card_pos.mpr ne) hc
  have u := lg_pow (by linarith : 0 < K) hK
  push_cast at u
  unfold precision
  rw [pow_add]
  linarith [power B,Nat.cast_le (α:=ℝ) |>.mpr len,
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) size]

structure Parameters (m c h ell R g d r B k : ℕ) : Prop where
  size : h ≤ m
  block : 0 < g
  price : 0 < ell
  cost : ell * R ≤ g
  steps : d ≤ B
  range : r ≤ B
  tail : 2*m*(r + k/ell) ≤ d*h
  space : ∃ a : ℕ, c ≤ 2^a ∧ a+d+g+r ≤ m

lemma Parameters.bound_le (p : Parameters m c h ell R g d r B k) (hm : 0 < m)
    (hn : n ≤ B) (hk : k ≤ B) :
    bound m d c g n k ell h (grid B) (precision B) ≤ 4 / 2^r := by
  obtain ⟨i,hi,hu⟩ := p.space
  rw [le_div_iff₀ (by positivity)]
  unfold bound
  linarith [loss_tail hn hk p.steps p.range,jitter_tail hk p.range,
    budget_tail hm p.size p.tail hi hu]

variable (L : Scheme I J D C) [Nonempty I]
theorem shared_test {q : P → J} {bits : C → P → Bool}
    {F : Finset (V J)} (hb : Binary F) {opt : Fn J} (hs : Supports F opt)
    (enc : Encoding L F q bits) (hh : ∀ i j, |L.H i j| ≤ H)
    (pin : L.pin = lockPrice q bits (lockSize J D H (grid B) d))
    (far : Apart (nullspace L.H) h) (rob : Robust (nullspace L.H) g ell R h)
    (par : Parameters (Fintype.card I) (Fintype.card C) h ell R g d r B k)
    {K : ℝ} (hk : 1 ≤ K) (hK : K ≤ tolerance B) (size : n ≤ B)
    (len : Fintype.card J ≤ B)
    {A : Set (Fn J)} {f : Fn J} (circuit : Shared J n k A) (out : f ∈ A) :
    Rate (fun z : Sample I D (grid B) d => Success F f K (point L z)) (4 / 2^r) := by
  have ex := expose L hb hs enc hh (grid_pos _) pin
  exact Rate.grow (finite_shared L far rob par.cost par.block par.price par.size hb hs ex
    (grid_pos B) hk (by unfold precision; positivity) (error_cap hb hs.ne hk hK size len)
    circuit out) (par.bound_le Fintype.card_pos size (circuit.forget.2.trans size))

#print axioms shared_test
end
end Astra.Finite
