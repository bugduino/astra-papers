import Scores
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I D C P : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype P]
   {T d M : ℕ}

def lockPrice (q : P → J) (bits : C → P → Bool) (M : ℕ) (c : C) :=
  (M:ℝ) • extend q (signs (bits c))

lemma bound_score {x p v : V J} (hv : ∀ i, v i = 0 ∨ v i = 1)
    {r : ℝ} (h : Within x p r) :
    |form v x - form v p| ≤ (Fintype.card J:ℝ)*r := by
  unfold form
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s:=univ) (f:=fun i => |v i*x i-v i*p i|) (g:=fun _ => r)
    fun i _ => by
      rcases hv i with hi|hi
      · simpa [hi] using (abs_nonneg _).trans (h i)
      · simpa [hi] using h i)

def rad (N H T d : ℕ) := U T d 0 + N * (T * U T d 0 * H)
def lockSize (J D : Type) [Fintype J] [Fintype D] (H T d : ℕ) :=
  2*Fintype.card J*rad (Fintype.card D) H T d + 1

structure Encoding (L : Scheme I J D C) (F : Finset (V J))
    (q : P → J) (bits : C → P → Bool) : Prop where
  attains : ∀ y, ∃ v ∈ F, v ∘ L.ix = word y ∧ v ∘ q = word (bits (L.report y))
  valid : ∀ y u, u ∈ F → u ∘ q = word (bits (L.report y)) →
    ∀ j, form (u ∘ L.ix) (L.H j) = form (word y) (L.H j)

variable (L : Scheme I J D C) {H : ℕ}

lemma extent (hh : ∀ i j, |L.H i j| ≤ H) (hp : 0 < T) (z : Sample I D T d) :
    Within (point L z) (L.pin (L.report z.1.2)) (rad (Fintype.card D) H T d) := by
  rcases z with ⟨⟨a,y⟩,b,e,w⟩
  have hc := (boxes hp L.ix L.inj (center L b) e a y (L.report y) w).1
  intro j
  rw [rad,Nat.cast_add,Nat.cast_mul]
  refine (abs_sub_le _ (center L b (L.report y) j) _).trans (add_le_add (hc j) ?_)
  simp only [center,draw,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  suffices ∀ i, |((b i).val:ℝ)*reportRows L.ix L.H i j| ≤ ↑(T * U T d 0 * H) by
    simpa using sum_le_sum (s:=univ) (fun i _ => this i)
  intro i
  rw [abs_mul,Nat.abs_cast,Nat.cast_mul]
  apply mul_le_mul (by exact_mod_cast (b i).isLt.le) _ (abs_nonneg _) (Nat.cast_nonneg _)
  by_cases mem : ∃ t, L.ix t = j
  · obtain ⟨t,rfl⟩ := mem
    simpa [reportRows,extend,L.inj.eq_iff] using hh i t
  · push_neg at mem
    simp [reportRows,extend,mem]

theorem expose {q : P → J} {bits : C → P → Bool}
    {F : Finset (V J)} (hb : Binary F) {opt : Fn J} (hs : Supports F opt)
    (enc : Encoding L F q bits) (hh : ∀ i j, |L.H i j| ≤ H) (hp : 0 < T)
    (pin : L.pin = lockPrice q bits (lockSize J D H T d)) :
    Exposes L F opt T d := by
  intro a y b e
  obtain ⟨v,hv,eq,mv⟩ := enc.attains y
  refine ⟨v,hv,eq,fun w => ?_⟩
  let z : Sample I D T d := ((a,y),b,e,w)
  obtain ⟨u,hu,top⟩ := (hs (point L z)).2
  refine le_antisymm (top.symm.le.trans ?_) ((hs _).1 _ hv)
  by_cases good : u ∘ q = word (bits (L.report y))
  · apply rises (hb u hu) eq
    unfold center
    rw [score_draw,score_draw]
    apply le_of_eq
    congr 1
    · simp [pin,lockPrice,score_scale,form_ext,mv,good]
    · apply sum_congr rfl
      intro i _
      rw [reportRows,form_ext,form_ext,eq,enc.valid _ _ hu good i]
  · have gap := pin_unit (fun j => hb u hu (q j)) _ good
    have hu' := (abs_le.mp (bound_score (hb u hu) (extent L hh hp z))).2
    have hv' := (abs_le.mp (bound_score (hb v hv) (extent L hh hp z))).1
    let m := lockSize J D H T d
    have less : form u (L.pin (L.report y)) + m ≤ form v (L.pin (L.report y)) := by
      rw [pin,lockPrice,score_scale,score_scale,form_ext,form_ext,mv]
      simpa [m,mul_add] using mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) m)
    change form u (point L z) ≤ form v (point L z)
    change form u (point L z) - form u (L.pin (L.report y)) ≤ _ at hu'
    change _ ≤ form v (point L z) - form v (L.pin (L.report y)) at hv'
    simp only [m,lockSize,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at less
    linarith

end
end Astra.Finite
