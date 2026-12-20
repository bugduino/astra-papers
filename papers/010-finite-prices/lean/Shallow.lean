import Adaptive
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I X : Type} {S T : Set X} {K : Space I}
    {l : Tape I X} {h d n : ℕ} {f a b : X → V I}

def Varies (f : X → V I) (S : Set X) := ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y
def bit (f : X → V I) (S : Set X) : ℝ := if Varies f S then 1 else 0
lemma Varies.up (v : Varies f T) (sub : T ⊆ S) : Varies f S :=
  let ⟨x,hx,y,hy,ne⟩ := v; ⟨x,sub hx,y,sub hy,ne⟩
lemma bit_pos (f : X → V I) (S) : 0 ≤ bit f S := by unfold bit; split <;> norm_num

def Two (f a b : X → V I) := ∀ S, ¬Varies a S → ¬Varies b S →
  ∀ x ∈ S, ∀ y ∈ S, f x ≠ f y → ∀ z ∈ S, f z = f x ∨ f z = f y

inductive Height (l : Tape I X) : ℕ → (X → V I) → Prop
  | leaf (v : V I) : Height l 0 (fun _ => v)
  | step {n f a b} : Height l n a → Height l n b → Wire l f → Two f a b → Height l (n+1) f

lemma Height.weaken {u : Tape I X} (p : Height l n f) (s : ∀ g ∈ l, g ∈ u) :
    Height u n f := by
  induction p with
  | leaf v => exact .leaf v
  | step _ _ w t x y => exact .step x y (w.weaken s) t

variable [Fintype I]

lemma bit_step (far : Apart K h) (safe : Safe S K l) (w : Wire l f) (br : Two f a b)
    (T : I → Set X) (sub : ∀ i, T i ⊆ S) (st : ∀ i, Safe (T i) (flatAt i) l) :
    ∑ i, bit f (T i) ≤ Fintype.card I * bit f S -
        (h:ℝ) * (bit f S - bit a S - bit b S) := by
  have all : ∑ i, bit f (T i) ≤ Fintype.card I * bit f S := by
    have hc (i) : bit f (T i) ≤ bit f S := by
      unfold bit
      split
      · rw [if_pos (Varies.up ‹_› (sub i))]
      · split <;> norm_num
    simpa using sum_le_sum (s:=univ) (fun i _ => hc i)
  by_cases norm : bit f S ≤ bit a S + bit b S
  · have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) h)
      (by linarith : bit f S - bit a S - bit b S ≤ 0)
    linarith
  have va : ¬Varies a S := fun u => by simp [bit,u] at norm; split_ifs at norm <;> norm_num at norm
  have vb : ¬Varies b S := fun u => by simp [bit,u] at norm; split_ifs at norm <;> norm_num at norm
  have vf : Varies f S := by by_contra nf; simp [bit,nf,va,vb] at norm
  simp only [bit,if_pos vf,if_neg va,if_neg vb,sub_zero,mul_one]
  obtain ⟨x,hx,y,hy,ne⟩ := vf
  let A := univ.filter fun i => (f x-f y) i ≠ 0
  have ca : (h:ℝ) ≤ A.card := by
    exact_mod_cast far _ (w.stable safe x hx y hy) (sub_ne_zero.mpr ne)
  calc
    _ ≤ ∑ i : I, (1 - if i ∈ A then 1 else 0 : ℝ) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ A
      · rw [if_pos hi,sub_self]
        have e : ¬Varies f (T i) := by
          rintro ⟨u,hu,v,hv,uv⟩
          have t : f u i - f v i = 0 := w.stable (st i) u hu v hv
          have z : f x i - f y i ≠ 0 := (mem_filter.mp hi).2
          have o := br _ va vb _ hx _ hy ne
          rcases o u (sub i hu) with hu'|hu' <;> rcases o v (sub i hv) with hv'|hv' <;>
            rw [hu',hv'] at t uv <;> first | exact uv rfl | exact z t | exact z (by linarith)
        rw [if_neg e]
      · rw [if_neg hi]
        split <;> norm_num
    _ ≤ _ := by
      rw [sum_sub_distrib,← sum_filter]
      have he : univ.filter (fun i => i ∈ A) = A := by ext; simp
      simp [he]; linarith

/-- Every variable parent whose children are both fixed pays directly.
The extra term reserves the loss for a parent of a variable child. -/
theorem potential (far : Apart K h) (p : Height l n f) :
    ∃ W : Set X → ℝ, (∀ S, bit f S ≤ W S) ∧ (∀ S, W S ≤ 8^n) ∧
      ∀ S, Safe S K l → ∀ T : I → Set X, (∀ i, T i ⊆ S) →
        (∀ i, Safe (T i) (flatAt i) l) →
          ∑ i, W (T i) ≤ Fintype.card I * W S - (h:ℝ)/2 * (W S + bit f S) := by
  induction p with
  | leaf v =>
    refine ⟨fun _ => 0,?_,?_,?_⟩ <;> simp [bit,Varies]
  | @step n f a b _ _ w t ih jh =>
    obtain ⟨A,ha,ua,da⟩ := ih
    obtain ⟨B,hb,ub,db⟩ := jh
    refine ⟨fun S => bit f S + 2*(A S+B S),fun S => ?_,fun S => ?_,?_⟩
    · dsimp only; linarith [(bit_pos a S).trans (ha S),(bit_pos b S).trans (hb S)]
    · have bf : bit f S ≤ 1 := by unfold bit; split <;> norm_num
      rw [pow_succ]
      dsimp only; linarith [ua S,ub S,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=n)]
    · intro S safe T sub st
      rw [sum_add_distrib,← mul_sum,sum_add_distrib]
      linarith [da S safe T sub st,db S safe T sub st,bit_step far safe w t T sub st]

end
end Astra.Finite
