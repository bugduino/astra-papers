import WindowLaw
namespace Astra.Finite.Interval
noncomputable section
open Classical Finset Lex
variable {I X : Type} [Fintype I] [Nonempty I] {K : Space I}
    {l : Ledger I} {q : List (V I)} {k ell g R h d b n : ℕ}

def sweep (d : ℕ) :
    (n : ℕ) → Stream I n d → Stream Bool n d → List (V I)
  | 0,_,_ => []
  | n+1,a,u => priorities (a 0) (u 0) ++ sweep d n (a ∘ Fin.succ) (u ∘ Fin.succ)

def report (y : I → Bool) (a : Stream I n d) : Stream Bool n d := fun j => y ∘ a j

def rest (q : List (V I)) (a : Stream I n d) (y : I → Bool) :=
  Lex.below (q ++ sweep d n a (report y a))

def wins (l : Ledger I) (g d : ℕ) (y : I → Bool) :
    (n : ℕ) → List (V I) → Stream I n d → ℕ
 | 0,_,_ => 0
 | n+1,q,a =>
    let r := more q (a 0) y
    (if count (Lex.below r) l + g ≤ count (Lex.below q) l then 1 else 0) +
      wins l g d y n r (a ∘ Fin.succ)

lemma inside (q : List (V I)) (a : Stream I n d) (y : I → Bool) :
    rest q a y ⊆ Lex.below q := by
  rintro _ ⟨s,rfl⟩
  exact ⟨_,List.append_assoc _ _ _⟩

lemma advance (a : Stream I (n+1) d) (q : List (V I)) (y : I → Bool) :
    rest q a y = rest (more q (a 0) y) (a ∘ Fin.succ) y := by
  simp only [rest,more,sweep,List.append_assoc]; rfl

lemma account (n : ℕ) (q : List (V I)) (a : Stream I n d) (y : I → Bool)
    (last : g ≤ count (rest q a y) l) :
    n = misses l g d y n q a + wins l g d y n q a ∧
    count (rest q a y) l + g*wins l g d y n q a ≤ count (Lex.below q) l := by
  induction n generalizing q with
  | zero => simp [misses,wins,rest,sweep]
  | succ n ih =>
    rw [advance] at last ⊢
    let r := more q (a 0) y
    have le : Lex.below r ⊆ Lex.below q := by
      rintro _ ⟨s,rfl⟩
      exact ⟨_,List.append_assoc _ _ _⟩
    have low := last.trans (count_mono (inside _ _ _) l)
    have red := count_mono le l
    obtain ⟨h1,h2⟩ := ih r (a ∘ Fin.succ) last
    rw [misses,wins]; dsimp only [slow]
    unfold r at h1 h2 red
    split_ifs <;> simp only [mul_add,mul_one,mul_zero] <;> omega
#print axioms account
end
end Astra.Finite.Interval
