import IntervalScore
namespace Astra.Finite.Interval
noncomputable section
open Classical Finset Lex
variable {I X : Type} [Fintype I] [Nonempty I] {K : Space I}
    {l : Ledger I} {q : List (V I)} {k ell g R h d b n : ℕ}
lemma miss_rate (p : Plan K ell g R h d) (ok : Legal l) (y : I → Bool) (n : ℕ)
    (safe : Safe (Lex.below q) K l) :
    Rate (fun a => n ≤ 2*misses l g d y n q a) (1/2^(R*n)) := by
  let P := fun a => n ≤ 2*misses l g d y n q a
  have hr : 1 ≤ R := by
    by_contra! h
    have := p.cost
    rw [show R = 0 by omega,mul_zero] at this
    have := p.hn; omega
  have hh : (2:ℝ)^(n+R*n)*ntrue P ≤ (2*(Fintype.card I:ℝ)^d)^n := by
    apply le_trans _ (moment p ok y n safe)
    unfold ntrue
    rw [mul_sum]
    refine sum_le_sum (fun a _ => ?_)
    split
    · rename_i h
      rw [mul_one]
      apply pow_le_pow_right₀ (by norm_num)
      have := Nat.mul_le_mul_left (2*R) h
      nlinarith only [this,Nat.le_mul_of_pos_left n hr]
    · rw [mul_zero]; positivity
  rw [pow_add,mul_pow] at hh
  have he := le_of_mul_le_mul_left (by rw [←mul_assoc]; exact hh :
    (2:ℝ)^n*(2^(R*n)*ntrue P) ≤ 2^n*((Fintype.card I:ℝ)^d)^n) (by positivity)
  change ntrue P ≤ _
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  simpa only [Stream,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using he

variable {E : Finset (V I)} {f : Fn I} {u : Angles I} {D : Type} [Fintype D]
def code (y : E) (i : I) := decide (y.val i = 1)

lemma swept (hb : Binary E) (w : E) (a : Stream I n d) :
    ∀ x ∈ sweep d n a (report (code w) a), ∀ v ∈ E, 0 ≤ form (w.val-v) x := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    intro x hx v hv
    rw [sweep] at hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      rw [axis_apply,Pi.sub_apply]
      simp only [report,code,sign,Function.comp_apply,decide_eq_true_eq]
      rcases hb w.val w.property (a 0 j) with hh|hh <;>
        rcases hb v hv (a 0 j) with eh|eh <;> norm_num [hh,eh]
    · exact ih (a ∘ Fin.succ) x h v hv

lemma match_code (hs : Supports E f) (hn : Near f u)
    (H : D → V I) (flat : ∀ j, Flat E (H j)) (hb : Binary E)
    (w : E) (a : Stream I n d) :
    ∃ q ∈ rest (check H) a (code w), u q = w.val := by
  have eq : word (code w) = w.val := by
    funext j
    rcases hb w.val w.property j with hh|hh <;> norm_num [word,code,hh]
  let c := sweep d n a (report (code w) a)
  let t := signs (code w) :: axes I
  refine ⟨(check H ++ c) ++ t,⟨t,rfl⟩,result hs hn _ w.property ?_ ?_⟩
  · intro x hx; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  intro v hv bad
  refine keep ?_ (show plus t (w.val-v) from ?_)
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      rw [fs,flat j _ w.property v hv,sub_self]
    · exact swept hb w a x h v hv
  · have h := pin_bound (hb v hv) (code w) (by rwa [eq])
    rw [eq] at h
    exact .inl (by rw [fs]; linarith)
#print axioms miss_rate
#print axioms match_code
end
end Astra.Finite.Interval
