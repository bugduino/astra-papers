import Vote
namespace Iso
open Finset
noncomputable section

variable {J P : Type} [Fintype J] [DecidableEq J]
local notation "q" => Fintype.card J

def draws (J : Type) [Fintype J] : D (Fin (Fintype.card J+1) → Row J) :=
  (D.avg (Fin (Fintype.card J+2))).bind fun j =>
    ((rowLaw J).vec j.val).map (pad (Fintype.card J+1))

omit [DecidableEq J] in
theorem draws_hit (s : Finset (V J)) (h : s.Nonempty) :
    1/(8*((q:ℝ)+2)) ≤ (draws J).E (fun a => bit ((slice s a).card = 1)) := by
  obtain ⟨t,ht,hu⟩ := good_length s h
  simp only [draws, D.eval_bind, D.eval_map, D.avg_eq, Fintype.card_fin]
  let g (j : Fin (q+2)) := ((rowLaw J).vec j.val).E (fun r =>
    bit ((slice s (pad (q+1) r)).card = 1))
  let j : Fin (q+2) := ⟨t,by omega⟩
  have hh : 1/8 ≤ g j := by
    change 1/8 ≤ ((rowLaw J).vec t).E _
    simp_rw [pad_eq s ht]
    exact hu
  have he := hh.trans (single_le_sum (f:=g) (s:=univ)
    (fun i _ => D.ge _ fun _ => (bit_bounds _).1) (mem_univ _))
  rw [← div_div, Nat.cast_add,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right he (by positivity)

def repetitions (a d : ℕ) := (a+1)*((16*(d+2))*(16*(d+2)))

theorem repeat_bound (a k : ℕ) (hk : 0 < k) :
    (a:ℝ) < ((a+1)*(k*k):ℕ) * ((1:ℝ)/k)^2 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  push_cast
  have he : ((a:ℝ)+1)*(k*k:ℝ)*(1/(k:ℝ))^2 = a+1 := by
    rw [← sq, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
  rw [he]; linarith

omit [DecidableEq J] in
theorem hash_list {Y : Type} [Fintype Y] (s : Y → Finset (V J)) {a : ℕ}
    (h : ∀ y, (s y).Nonempty) (hc : Fintype.card Y ≤ 2^a) :
    ∃ tests : Fin (repetitions a q) → Fin (q+1) → Row J,
      ∀ y, ∃ i, (slice (s y) (tests i)).card = 1 := by
  let c (r : Fin (q+1) → Row J) (y : Y) := -1 * bit ((slice (s y) r).card=1)
  let η := (1:ℝ)/(16*(q+2):ℕ)
  have he : η = 1/(16*((q:ℝ)+2)) := by unfold η; push_cast; rfl
  have hp : 0 < η := by rw [he]; positivity
  have hs : η ≤ 1 := by
    rw [he, div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg (α:=ℝ) q)]
  have bound (r y) : |c r y| ≤ 1 := by
    unfold c
    rw [neg_one_mul, abs_neg, abs_of_nonneg (bit_bounds _).1]
    exact (bit_bounds _).2
  have weak (p : D Y) : ∃ r, p.E (c r) ≤ -2*η := by
    obtain ⟨r,hr⟩ := (draws J).pick (fun r => p.E (c r))
    refine ⟨r, hr.trans ?_⟩
    rw [D.swap]
    apply p.le
    intro y
    unfold c
    rw [D.mul, he]
    have hm : -2 * (1/(16*((q:ℝ)+2))) = -1 * (1/(8*((q:ℝ)+2))) := by
      field_simp
      ring
    rw [hm,neg_one_mul,neg_one_mul]
    exact neg_le_neg (draws_hit _ (h y))
  have ht : (a:ℝ) < repetitions a q * η^2 := repeat_bound a _ (by positivity)
  obtain ⟨rs,hrs⟩ := boost hc c bound hp hs ht weak
  refine ⟨rs,fun y => ?_⟩
  by_contra! hno
  have hall (i) : c (rs i) y = 0 := by simp [c,hno i]
  have hx := hrs y
  simp [hall] at hx

def hashed (h : V P × V J → Bool) (a : Fin (q+1) → Row J) (x : V P × V J) :=
  h x && decide (accepts a x.2)
def hashCost (n d : ℕ) := n+(d+1)*(d*2+1+1)+1

theorem hashed_small {n : ℕ} (h : V P × V J → Bool) (hh : Sig (reads P J) n h)
    (a : Fin (q+1) → Row J) : Sig (reads P J) (hashCost n q) (hashed h a) := by
  have row (j : Fin (q+1)) : Sig (reads P J) (q*2+1)
      (fun p : V P × V J => !((a j).val p.2)) :=
    (dot_fixed (a j) Prod.snd (m:=0) (A:=reads P J)
      (fun k => wire (.inr ⟨k,rfl⟩))).neg
  have hq := all_signals _ row
  simpa [hashCost,hashed,accepts] using hh.two hq and

end
end Iso
