import Window
namespace Astra.Finite.Interval
noncomputable section
open Classical Finset Lex
variable {I X : Type} [Fintype I] [Nonempty I] {K : Space I}
    {l : Ledger I} {q : List (V I)} {k ell g R h d b n : ℕ}
abbrev Stream (I : Type) (n d : ℕ) := Fin n → Fin d → I
def more (q : List (V I)) (a : Fin d → I) (y : I → Bool) :=
  q ++ priorities a (y ∘ a)

def misses (l : Ledger I) (g d : ℕ) (y : I → Bool) :
    (n : ℕ) → List (V I) → Stream I n d → ℕ
 | 0,_,_ => 0
 | n+1,q,a =>
    let r := more q (a 0) y
    (if slow l g (Lex.below q) (Lex.below r) then 1 else 0) + misses l g d y n r (a ∘ Fin.succ)

lemma moment (p : Plan K ell g R h d) (ok : Legal l) (y : I → Bool) (n : ℕ)
    (safe : Safe (Lex.below q) K l) :
    ∑ a : Stream I n d, (2:ℝ)^(4*R*misses l g d y n q a) ≤
      (2*(Fintype.card I:ℝ)^d)^n := by
  induction n generalizing q with
  | zero => simp [misses]
  | succ n ih =>
    let f := fun a : Fin d → I => slow l g (Lex.below q) (Lex.below (more q a y))
    have step := window p ok.1 safe (visit ok q y d)
    let w := fun a => if f a then (2:ℝ)^(4*R) else 1
    have low : (∑ a, w a) ≤ 2*(Fintype.card I:ℝ)^d := by
      calc
        _ ≤ ∑ a, (1+2^(4*R)*(if f a then (1:ℝ) else 0)) := by
          refine sum_le_sum (fun a _ => ?_)
          unfold w; split <;> simp
        _ ≤ _ := by
          rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
            Fintype.card_fin,Nat.cast_pow,mul_one]
          change _ + 2^(4*R)*ntrue f ≤ _
          rw [two_mul]
          exact add_le_add (le_refl _) step
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin d → I)),Fintype.sum_prod_type,
        pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low (by positivity))
    rw [sum_mul]
    refine sum_le_sum (fun a _ => ?_)
    have sub : Lex.below (more q a y) ⊆ Lex.below q := by
      rintro _ ⟨s,rfl⟩
      exact ⟨_ ,List.append_assoc _ _ _⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (safe.restrict sub))
      (show 0 ≤ w a by unfold w; split <;> positivity))
    rw [mul_sum]
    refine sum_le_sum (fun z _ => ?_)
    change 2^(4*R*misses l g d y (n+1) q (Fin.cons a z)) ≤ _
    rw [misses]
    have eq : (Fin.cons a z : Stream I (n+1) d) ∘ Fin.succ = z := by funext j; simp
    simp only [Fin.cons_zero,eq,mul_add,pow_add,w,f]
    split <;> simp
#print axioms moment
end
end Astra.Finite.Interval
