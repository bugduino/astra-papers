import Programs

namespace Astra
noncomputable section
open Classical Finset Submodule Real
variable {I J : Type} [Fintype I] [Fintype J]

def weight (w X : V I) : ℝ := ∏ i, if w i = 1 then X i else 1
def partition (F : Finset (V I)) (X : V I) : ℝ := ∑ w ∈ F, weight w X

def Approximates (F : Finset (V I)) (K : ℝ) (f : Fn I) : Prop :=
  1 ≤ K ∧ ∀ X : V I, (∀ i, 0 < X i) →
    partition F X / K ≤ f X ∧ f X ≤ K * partition F X

variable {F : Finset (V J)} {w : V J} {f h : Fn J} {K : ℝ}

lemma optimum_exists (he : F.Nonempty) : ∃ h, Supports F h := by
  have he' : ∀ x : V J, ∃ w ∈ F, ∀ z ∈ F, form z x ≤ form w x :=
    fun x => F.exists_max_image (fun w => form w x) he
  choose w hw hm using he'
  exact ⟨fun x => form (w x) x, fun x => ⟨hm x,w x,hw x,rfl⟩⟩

lemma weight_exp (hb : Binary F) (hw : w ∈ F) (x : V J) :
    weight w (zoom x) = exp (form w x) := by
  unfold weight form
  rw [Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rcases hb w hw i with h|h <;> simp [h,zoom]

lemma sandwich (hb : Binary F) (hs : Supports F h) (x : V J) :
    exp (h x) ≤ partition F (zoom x) ∧
    partition F (zoom x) ≤ (F.card : ℝ) * exp (h x) := by
  have eq : partition F (zoom x) = ∑ w ∈ F, exp (form w x) :=
    sum_congr rfl (fun w hw => weight_exp hb hw x)
  rw [eq]
  obtain ⟨hu,y,hy,he⟩ := hs x
  constructor
  · rw [← he]
    exact single_le_sum (f:=fun w => exp (form w x)) (fun w _ => (exp_pos _).le) hy
  · have hh := F.sum_le_card_nsmul (fun w => exp (form w x)) (exp (h x))
      (fun w hw => exp_le_exp.mpr (hu w hw))
    simpa [nsmul_eq_mul] using hh

lemma Approximates.log_close (hap : Approximates F K f) (hb : Binary F)
    (hs : Supports F h) :
    close h (logs f) (max (log K) (log (K * (F.card : ℝ)))) := by
  intro x
  have hp : 0 < K := zero_lt_one.trans_le hap.1
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hs.ne
  obtain ⟨hlo,hup⟩ := sandwich hb hs x
  obtain ⟨hf,hf'⟩ := hap.2 (zoom x) (fun _ => exp_pos _)
  have hl := (div_le_div_of_nonneg_right hlo hp.le).trans hf
  have hu := hf'.trans (mul_le_mul_of_nonneg_left hup hp.le)
  rw [← mul_assoc] at hu
  have a := log_le_log (div_pos (exp_pos _) hp) hl
  have b := log_le_log ((div_pos (exp_pos _) hp).trans_le hl) hu
  rw [log_div (exp_pos _).ne' hp.ne',log_exp] at a
  rw [log_mul (mul_pos hp hc).ne' (exp_pos _).ne',log_exp] at b
  unfold logs
  exact abs_le.mpr ⟨by linarith [le_max_right (log K) (log (K * (F.card : ℝ)))],
    by linarith [le_max_left (log K) (log (K * (F.card : ℝ)))]⟩

variable {n g ell R t : ℕ} {p : I → J} {A : Set (Fn J)}

lemma Compiled.lower {S : Reg J} (hc : Compiled n S) (hk : Known S h)
    (hs : Supports F h) (hf : HardFace F p g ell R t) : ell*t ≤ n := by
  obtain ⟨l,hl,rfl⟩ := hc
  obtain ⟨a,ha,hr⟩ := hk
  exact hf.bound (l:=l) ⟨S,hl,ha⟩ (hr.support hs)

theorem signed_lower (hf : HardFace F p g ell R t)
    (hc : Signed J n A) (hout : f ∈ A) (hs : Supports F f) :
    ell*t ≤ n := by
  obtain ⟨S,hn,hh⟩ := hc.compile
  exact hn.lower (hh _ hout) hs hf

theorem signed_bounded_error (hf : HardFace F p g ell R t)
    (hc : Signed J n A) (hout : f ∈ A)
    (hs : Supports F h) (herr : ∀ x, |h x - f x| ≤ K) :
    ell*t ≤ n := by
  obtain ⟨S,hn,hh⟩ := hc.compile
  exact hn.lower ((hh _ hout).change (C:=K) herr) hs hf

theorem positive_lower (hf : HardFace F p g ell R t) (hb : Binary F)
    (hc : Positive J n A) (hout : f ∈ A) (hap : Approximates F K f) :
    ell*t ≤ n := by
  have he : F.Nonempty := hf.face.ne.mono hf.face.sub
  obtain ⟨h,hs⟩ := optimum_exists he
  obtain ⟨S,hn,hh⟩ := hc.compile
  exact hn.lower ((hh _ hout).change (hap.log_close hb hs)) hs hf

#print axioms positive_lower
#print axioms signed_lower
#print axioms signed_bounded_error
end
end Astra
