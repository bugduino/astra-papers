import Arithmetic
namespace Astra.Finite
noncomputable section
open Classical Finset Real
variable {J : Type} [Fintype J] {n l m : ℕ} {a b f g : Fn J}

structure Shadow (n l : ℕ) (f a : Fn J) : Prop where
  fast : Fast n a
  form : Formula J l a
  cost : l ≤ 2^n
  pos : ∀ p, 0 < f (prices p)
  error : ∀ p, |lg (f (prices p)) - a p| + 1 ≤ l

lemma Shadow.base {v : Line J} (r : Tracks 0 f (fun _ => v))
    (h : ∀ p, lg (f (prices p)) = value v p) : Shadow 0 1 f (value v) :=
  ⟨Fast.bare r.reg,constant_both r.reg,by simp,r.pos,fun p => by simp [h]⟩

lemma Shadow.up (u : Shadow n l f a) : Shadow (n+1) l f a :=
  ⟨u.fast.up,u.form,u.cost.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)),
    u.pos,u.error⟩

lemma Shadow.joint (u : Shadow n l f a) (v : Shadow n m g b) : l+m ≤ 2^(n+1) := by
  rw [pow_succ]
  have := u.cost
  have := v.cost
  omega

lemma Shadow.mul (u : Shadow n l f a) (v : Shadow n m g b) : Shadow (n+1) (l+m) (f*g) (a+b) := by
  refine ⟨u.fast.plus v.fast,Formula.pair .plus u.form v.form,u.joint v,
    fun p => mul_pos (u.pos p) (v.pos p),fun p => ?_⟩
  rw [Pi.mul_apply,lg,log_mul (u.pos p).ne' (v.pos p).ne',add_div,
    Pi.add_apply,add_sub_add_comm,Nat.cast_add]
  rw [← lg,← lg]
  linarith [u.error p,v.error p,abs_add_le (lg (f (prices p))-a p) (lg (g (prices p))-b p)]

lemma Shadow.div (u : Shadow n l f a) (v : Shadow n m g b) : Shadow (n+1) (l+m) (f/g) (a-b) := by
  refine ⟨u.fast.minus v.fast,by simpa [join,sub_eq_add_neg] using Formula.pair .plus u.form v.form.neg,u.joint v,
    fun p => div_pos (u.pos p) (v.pos p),fun p => ?_⟩
  rw [Pi.div_apply,lg,log_div (u.pos p).ne' (v.pos p).ne',sub_div,
    Pi.sub_apply,sub_sub_sub_comm,Nat.cast_add]
  rw [← lg,← lg]
  linarith [u.error p,v.error p,abs_sub (lg (f (prices p))-a p) (lg (g (prices p))-b p)]

lemma Shadow.add (u : Shadow n l f a) (v : Shadow n m g b) : Shadow (n+1) (l+m) (f+g) (a ⊔ b) := by
  refine ⟨u.fast.maximum v.fast,Formula.pair .high u.form v.form,u.joint v,
    fun p => add_pos (u.pos p) (v.pos p),fun p => ?_⟩
  have one : |lg (f (prices p)+g (prices p)) -
      max (lg (f (prices p))) (lg (g (prices p)))| ≤ 1 := by
    unfold lg
    rw [max_div_div_right lp.le,← sub_div,abs_div,abs_of_pos lp,div_le_iff₀ lp,one_mul]
    exact log_pair (u.pos p) (v.pos p)
  let t := (l:ℝ)+m-2
  have h : |lg (f (prices p))-a p| ≤ t := by
    unfold t
    linarith [u.error p,v.error p,abs_nonneg (lg (g (prices p))-b p)]
  have r : |lg (g (prices p))-b p| ≤ t := by
    unfold t
    linarith [u.error p,v.error p,abs_nonneg (lg (f (prices p))-a p)]
  rw [Pi.add_apply,Pi.sup_apply,Nat.cast_add]
  apply le_trans (add_le_add_right ((abs_sub_le _ _ _).trans (add_le_add one (maximum_bound h r))) _)
  unfold t
  linarith

theorem simulate (p : Rational J n l f) : ∃ a, Shadow n l f a := by
  induction p with
  | var i =>
    exact ⟨_,Shadow.base (input_ok 0 i) fun p => by
      simp [lg,prices,mul_div_cancel_right₀ _ lp.ne']⟩
  | const h => exact ⟨_,Shadow.base (const_ok 0 h) fun _ => by simp⟩
  | up _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,u.up⟩
  | mul _ _ ih jh =>
    obtain ⟨_,u⟩ := ih
    obtain ⟨_,v⟩ := jh
    exact ⟨_,u.mul v⟩
  | div _ _ ih jh =>
    obtain ⟨_,u⟩ := ih
    obtain ⟨_,v⟩ := jh
    exact ⟨_,u.div v⟩
  | add _ _ ih jh =>
    obtain ⟨_,u⟩ := ih
    obtain ⟨_,v⟩ := jh
    exact ⟨_,u.add v⟩

theorem Shadow.track (u : Shadow n l f a) (h : Fast m a) (c : l ≤ 2^m) :
    ∃ b, Built m b ∧ Tracks m f b := by
  obtain ⟨b,hb,r,e⟩ := h
  refine ⟨b,hb,u.pos,r,fun p => ?_⟩
  have hc : (l:ℝ) ≤ 2^m := by exact_mod_cast c
  rw [e]
  linarith [u.error p]
end
end Astra.Finite
