import Agreement
import Gadget

/-! Graph ports and their orientation bits at real coordinates.
This also covers the special template where unrelated pairs coincide. -/
namespace Study003.Graph
noncomputable section
open Classical Finset Study003.Link
variable {U ι : Type}

def middle (cs : List (Cmd U ι)) := 2*cs.length + auxCount cs

theorem step_count (f : U → ℝ) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (σ : ι → Bool) (n : ℕ) (cs : List (Cmd U ι))
    (bs : Bits (auxCount cs)) :
    (runSteps f T s P Z σ n cs bs).length = middle cs + 1 := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [runSteps,entrySteps,auxSteps,List.length_append,
      List.length_cons,List.length_nil,ih,middle,auxCount] <;> omega

/-- The selected destinations read one fresh bit at each step. -/
def Dest (f g : U → ℝ) (P : ℕ → Ports U) (Z : Ports U) (n : ℕ)
    (cs : List (Cmd U ι)) {r : ℕ} (x : Bits r) : Prop :=
  ∀ i : Fin r, let A := if i.val < middle cs then P (n+i.val) else Z
               pairAt g A = readPair (pairAt f A) (x i)

theorem aligned_steps {f g : U → ℝ} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U}
    {Z : Ports U} {σ : ι → Bool} {n : ℕ} {cs : List (Cmd U ι)}
    {bs : Bits (auxCount cs)} {x : Bits (runSteps f T s P Z σ n cs bs).length}
    (hv : readVars f g T σ) (hr : reads f g cs bs) (hd : Dest f g P Z n cs x) :
    Aligned g (arcs T s P Z n cs) (runSteps f T s P Z σ n cs bs) x := by
  induction cs generalizing n with
  | nil => exact ⟨rfl,hd ⟨0,by rw [step_count]; omega⟩,hv s,trivial⟩
  | cons c cs ih =>
    cases c with
    | entry r q i =>
      have h0 := hd ⟨0,by rw [step_count]; omega⟩
      have h1 := hd ⟨1,by rw [step_count]; simp [middle,auxCount]⟩
      dsimp only [Nat.add_zero] at h0 h1
      have len : middle (.entry r q i :: cs) = middle cs + 2 := by
        simp only [middle,List.length_cons,auxCount]; omega
      rw [if_pos (by omega)] at h0 h1
      refine ⟨congrArg Kind.L hr.1,h0,hv i,congrArg Kind.R hr.2.1,h1,hv i,
        ih hr.2.2 ?_⟩
      intro j
      have h := hd j.succ.succ
      simp only [Fin.val_succ,len] at h
      rw [show n+(j.val+1+1) = n+2+j.val by omega,
        if_congr (show j.val+1+1 < middle cs + 2 ↔ j.val < middle cs by omega) rfl rfl] at h
      exact h
    | aux r q A xs =>
      have h0 := hd ⟨0,by rw [step_count]; omega⟩
      have h1 := hd ⟨1,by rw [step_count]; simp [middle,auxCount]⟩
      have h2 := hd ⟨2,by rw [step_count]; simp [middle,auxCount]; omega⟩
      dsimp only [Nat.add_zero] at h0 h1 h2
      have len : middle (.aux r q A xs :: cs) = middle cs + 3 := by
        simp only [middle,List.length_cons,auxCount]; omega
      rw [if_pos (by omega)] at h0 h1 h2
      refine ⟨congrArg Kind.L hr.1,h0,hr.2.2.1,congrArg Kind.R hr.2.1,h1,hr.2.2.1,
        rfl,h2,hr.2.2.1,ih hr.2.2.2 ?_⟩
      intro j
      have h := hd j.succ.succ.succ
      simp only [Fin.val_succ,len] at h
      rw [show n+(j.val+1+1+1) = n+3+j.val by omega,
        if_congr (show j.val+1+1+1 < middle cs + 3 ↔ j.val < middle cs by omega)
          rfl rfl] at h
      exact h

theorem real_path (t : Test) (f g : U → ℝ) (hg : ∀ u, g u ≤ 1) (S : Ports U)
    (T : ι → Ports U) (s : ι) (P : ℕ → Ports U) (Z : Ports U)
    (σ : ι → Bool) (cs : List (Cmd U ι)) (bs : Bits (auxCount cs))
    (x : Bits ((runSteps f T s P Z σ 0 cs bs).length+1))
    (hv : readVars f g T σ) (hr : reads f g cs bs)
    (hs : pairAt g S = readPair (pairAt f S) (headBit x))
    (hd : Dest f g P Z 0 cs (remaining x)) :
    signal t (pathRows S (arcs T s P Z 0 cs) ++ extras T cs) (Z false) (Z true) g =
      pathAt t (pairAt f S) (runSteps f T s P Z σ 0 cs bs) x * auxProduct f T σ cs bs := by
  have he := Graph.path_eval t g hg S (arcs T s P Z 0 cs)
  rw [finish_arcs] at he
  rw [signal, eval_append,← mul_assoc,← show pairAt g Z =
    (⟨g (Z false), g (Z true)⟩ : Pair) from rfl,he,
    aligned_route t _ hs (aligned_steps hv hr hd),extras_eval hg hv hr,pathAt,← hs]
  rfl

theorem good_steps (T : ι → Pair) (s : ι) (P : ℕ → Pair) (Z : Pair)
    (ht : ∀ i, Good (T i)) (hp : ∀ i, Good (P i)) (hz : Good Z)
    (S : Pair) (hs : Good S) (n : ℕ) (xs : List (Item ι))
    (h : ∀ x ∈ xs, match x with
      | .entry r q _ => 0 < r ∧ 0 < q
      | .aux r q A _ => 0 < r ∧ 0 < q ∧ Good A) :
    GoodPath S (zeroSteps T s P Z n xs) := by
  induction xs generalizing S n with
  | nil => exact ⟨hs,ht s,trivial,hz⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    cases x with
    | entry r q i =>
      exact ⟨hs,ht i,a.1,hp n,ht i,a.2,ih _ (hp (n+1)) (n+2) b⟩
    | aux r q A _ =>
      exact ⟨hs,a.2.2,a.1,hp n,a.2.2,a.2.1,hp (n+1),a.2.2,trivial,
        ih _ (hp (n+2)) (n+3) b⟩

#print axioms real_path

theorem split_sum {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → Bool) → ℝ) :
    ∑ i, f i = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f,Fintype.sum_prod_type]
  rfl

def resize {m n : ℕ} (h : m = n) : Bits m ≃ Bits n :=
  (finCongr h).arrowCongr (Equiv.refl Bool)

theorem resize_bit {m n : ℕ} (h : m = n) (x : Bits m) (i : Fin n) (j : Fin m)
    (e : i.val = j.val) : resize h x i = x j := by
  exact congrArg x (show (finCongr h).symm i = j from Fin.ext e)

end
end Study003.Graph
