import Response
import Slices
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J D : Type} [Fintype J] [Fintype D]

def Integral {J : Type} (x : V J) := ∀ j, ∃ t : ℤ, x j = t
def grad {J : Type} (a : Line J) : V J := a ∘ some
def moves (H : D → V J) (a b : Line J) := ∃ i, form (grad a - grad b) (H i) ≠ 0

def draw {M : ℕ} (p : V J) (H : D → V J) (s : D → Fin M) : V J :=
  fun j => p j + ∑ i, (s i).val * H i j

lemma minstep {a b d : V J} (ha : Integral a) (hb : Integral b) (hd : Integral d)
    (ne : form (a-b) d ≠ 0) : 1 ≤ |form (a-b) d| := by
  choose x hx using ha
  choose y hy using hb
  choose w hw using hd
  let z : ℤ := ∑ i, (x i - y i)*w i
  have he : form (a-b) d = z := by simp [z,form,hx,hy,hw]
  rw [he] at ne ⊢
  have hz : z ≠ 0 := by exact_mod_cast ne
  exact_mod_cast (show (1:ℤ) ≤ |z| by have h := abs_pos.mpr hz; omega)

variable {M n k : ℕ}

omit [Fintype J] in
lemma draw_diff [DecidableEq D] (p : V J) (H : D → V J) (s : D → Fin M) (i : D) (u v : Fin M)
    (j : J) :
    draw p H (Function.update s i u) j - draw p H (Function.update s i v) j =
      (u.val-(v.val:ℝ)) * H i j := by
  unfold draw
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single i]
  · simp [sub_mul]
  · intro j _ h; simp [h]
  · simp

lemma value_diff (a b : Line J) (p q : V J) :
    value a p-value b p-(value a q-value b q) =
      ∑ i, (grad a i - grad b i)*(p i-q i) := by
  unfold value
  rw [sub_sub_sub_comm,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [grad]; ring

/-- An elementary anti-concentration estimate on the actual finite integer grid. -/
theorem affine_slice [DecidableEq D] (p : V J) (H : D → V J) (hH : ∀ i, Integral (H i)) (hp : 0 < M)
    {a b : Line J} (ha : Integral (grad a)) (hb : Integral (grad b)) {E : ℝ} (pos : 0 ≤ E) :
    ntrue (fun s : D → Fin M => moves H a b ∧
        |value a (draw p H s)-value b (draw p H s)| ≤ E) ≤
      Fintype.card (D → Fin M) * ((2*E+1)/M) := by
  by_cases h : moves H a b
  case neg =>
    rw [ntrue_small (fun _ z => h z.1)]
    positivity
  obtain ⟨i,mv⟩ := h
  let f (s : D → Fin M) := value a (draw p H s)-value b (draw p H s)
  refine (ntrue_le (A:=fun s => |f s| ≤ E) (fun s h => h.2)).trans ?_
  apply scalar_slice (m:=fun _ => M) i hp f pos
  intro s u v
  have e : f (Function.update s i u)-f (Function.update s i v) =
      (u.val-(v.val:ℝ)) * form (grad a-grad b) (H i) := by
    unfold f
    rw [value_diff,form,mul_sum]
    exact sum_congr rfl fun j _ => by rw [draw_diff,Pi.sub_apply]; ring
  rw [e,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (minstep ha hb (hH i) mv)

def Within (p q : V J) (s : ℝ) := ∀ i, |p i-q i| ≤ s

lemma close_center {u : Family J} (r : Regular n u) {p q : V J} {s : ℝ}
    (hs : 0 ≤ s) (h : Within p q s) :
    |value (u p) q - value (u q) q| ≤ 2^(n+1)*s := by
  have v := r.2 p q s hs h
  have w := v.2 p
  rw [abs_sub_comm] at w
  exact (abs_sub_le _ _ _).trans ((add_le_add w v.1).trans (by rw [pow_succ]; linarith))

lemma integral_cover {u : Family J} {l : Tape (Option J) (V J)}
    (ord : Ordered l) (w : Wire l u) (reg : Regular n u) (len : l.length ≤ k) :
    ∃ B : Finset (Line J), B.card ≤ 2^k ∧ (∀ x, u x ∈ B) ∧ ∀ a ∈ B, Integral (grad a) := by
  obtain ⟨A,hA,h⟩ := output_cover ord w Set.univ
  refine ⟨A.filter (fun a => Integral (grad a)),
    (card_filter_le _ _).trans (hA.trans (Nat.pow_le_pow_right (by decide)
      ((count_le _ _).trans len))),fun x => mem_filter.mpr ⟨h x trivial,reg.1 x⟩,
      fun a ha => (mem_filter.mp ha).2⟩
end
end Astra.Finite
