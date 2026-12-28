import DepthCut

/-! Advancing the two density bounds through a conditional split.
One keeps the word and forgets W. The other keeps the previous
tag and W. The second comparison tests *joint* densities. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

variable {V Y Z : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype Z]
    {p v t r b d ε : ℝ} {l : ℕ}

abbrev Hall (Z V Y : Type) := Z × Finset V × Y
abbrev Pair (V Y : Type) := Masks V × Y

structure Input (P : Law Y) (ξ : Sample Z) (r b d : ℝ) (s : Sample (Hall Z V Y)) : Prop where
  upper : s.mass ≤ 1
  base : ∀ f : Y → Finset V → ℝ, (∀ y U, 0 ≤ f y U) →
    s (fun a => f a.2.2 a.2.1) ≤ b * Sample.law P (fun y => draw r (f y))
  tag : ∀ f : Z → Finset V → ℝ, (∀ z U, 0 ≤ f z U) →
    s (fun a => f a.1 a.2.1) ≤ d * ξ (fun z => draw r (f z))

structure Output (P : Law Y) (v p b d : ℝ) (s : Sample (Pair V Y)) : Prop where
  upper : s.mass ≤ 1
  base : ∀ f : Y → Finset V → ℝ, (∀ y A, 0 ≤ f y A) →
    s (fun a => f a.2 a.1.1) ≤ b * Sample.law P (fun y => draw v (f y))
  joint : ∀ f : Y → Masks V → ℝ, (∀ y a, 0 ≤ f y a) →
    s (fun a => f a.2 a.1) ≤ d * Sample.law P
      (fun y => draw v (fun A => draw p (fun W => f y (A,W))))

variable {P : Law Y} {ξ : Sample Z} {s : Sample (Hall Z V Y)}
  {h : Cut r v t p} {S : Hall Z V Y → Finset V}

def advance (h : Cut r v t p) (S : Hall Z V Y → Finset V) (x : Hall Z V Y)
    (Q : Masks V → Prop) : Sample (Pair V Y) :=
  ((h.act x.2.1 (S x)).keep Q).bind fun a => Sample.pure (a,x.2.2)

omit [Fintype Z] in
lemma advance_pos {x : Hall Z V Y} {Q : Masks V → Prop} {a : Pair V Y}
    (ha : 0 < (advance h S x Q).wt a) : Q a.1 ∧ a.2 = x.2.2 := by
  obtain ⟨m,hm,he⟩ := Sample.bind_pos ha
  obtain rfl := Sample.pure_pos he
  exact ⟨(Sample.keep_pos hm).2,rfl⟩

omit [Fintype Z] in
lemma advance_le (h : Cut r v t p) (S : Hall Z V Y → Finset V) (x : Hall Z V Y)
    (Q : Masks V → Prop) {f : Pair V Y → ℝ} (hf : ∀ a, 0 ≤ f a) :
    advance h S x Q f ≤ h.act x.2.1 (S x) (fun m => f (m,x.2.2)) :=
  Sample.keep_le (h.act x.2.1 (S x)) Q (f:=fun m => f (m,x.2.2)) (fun _ => hf _)

lemma Input.output (hi : Input P ξ r b d s) (h : Cut r v t p)
    (hl : ∀ x, 0 < s.wt x → (S x).card ≤ l)
    (Q : Hall Z V Y → Masks V → Prop) :
    Output P v p b (Cut.inflate t p l * b) (s.bind fun x => advance h S x (Q x)) := by
  constructor
  · refine le_trans (s.le ?_) hi.upper
    intro x _
    exact (advance_le h S x (Q x) (f:=fun _ => 1) (fun _ => zero_le_one)).trans_eq (h.act_mass _ _)
  · intro f hf
    let g (y : Y) (U : Finset V) := h.act U ∅ (fun a => f y a.1)
    have hh := hi.base g (fun y U => Sample.nonneg _ (fun _ => hf _ _))
    have he (y : Y) : draw r (g y) = draw v (f y) := by
      unfold g
      rw [h.act_ref]
      simp only [draw_const]
    simp_rw [he] at hh
    refine le_trans (s.le ?_) hh
    intro x _
    exact (advance_le h S x (Q x) (f:=fun a => f a.2 a.1.1) (fun _ => hf _ _)).trans_eq
      (h.split_left x.2.1 (S x) (f x.2.2))
  · intro f hf
    let g (y : Y) (U : Finset V) := h.act U ∅ (f y)
    have hh := hi.base g (fun y U => Sample.nonneg _ (fun _ => hf _ _))
    have he (y : Y) : draw r (g y) = draw v (fun A => draw p (fun W => f y (A,W))) :=
      h.act_ref _
    simp_rw [he] at hh
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (h.inflate_nn l))
    rw [← s.mul]
    refine s.le ?_
    intro x hx
    exact (advance_le h S x (Q x) (f:=fun a => f a.2 a.1) (fun _ => hf _ _)).trans
      (h.act_density (hl x hx) _ (hf _))

lemma Input.exception (hi : Input P ξ r b d s) (h : Cut r v t p)
    (hl : ∀ x, 0 < s.wt x → (S x).card ≤ l) (B : Z → Finset V → Prop) :
    s (fun x => (h.act x.2.1 (S x)).prob (fun a => B x.1 a.2)) ≤
      Cut.inflate t p l * d * ξ (fun z => draw p (ind (B z))) := by
  let g (z : Z) (U : Finset V) := h.act U ∅ (fun a => ind (B z) a.2)
  have hh := hi.tag g (fun z U => Sample.nonneg _ (fun _ => ind_nn _ _))
  have he (z : Z) : draw r (g z) = draw p (ind (B z)) := by
    unfold g
    rw [h.act_ref]; simp only [draw_const]
  simp_rw [he] at hh
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (h.inflate_nn l))
  rw [← s.mul]
  exact s.le fun x hx => h.act_density (hl x hx) _ (fun _ => ind_nn _ _)

lemma Input.transition (hi : Input P ξ r b d s) (h : Cut r v t p)
    (he : 0 ≤ ε) (hl : ∀ x, 0 < s.wt x → (S x).card ≤ l)
    (B : Z → Finset V → Prop) (Q : Hall Z V Y → Masks V → Prop)
    (hq : ∀ x, 0 < s.wt x → (h.act x.2.1 (S x)).prob (fun a => ¬ Q x a) ≤ ε) :
    s.mass - (ε + Cut.inflate t p l * d * ξ (fun z => draw p (ind (B z)))) ≤
      (s.bind fun x => advance h S x (fun a => Q x a ∧ ¬ B x.1 a.2)).mass := by
  let f (x : Hall Z V Y) := (h.act x.2.1 (S x)).prob (fun a => B x.1 a.2)
  let g (x : Hall Z V Y) := (advance h S x (fun a => Q x a ∧ ¬ B x.1 a.2)).mass
  have hh : s.mass ≤ s (fun x => g x + (ε + f x)) := by
    refine s.le ?_
    intro x hx
    change 1 ≤ g x + (ε + f x)
    let R := h.act x.2.1 (S x)
    have h₁ : g x = (R.keep (fun a => Q x a ∧ ¬ B x.1 a.2)).mass := rfl
    rw [h₁,Sample.keep_mass,show R.mass = 1 from h.act_mass _ _,
      show (fun a => ¬ (Q x a ∧ ¬ B x.1 a.2)) = (fun a => ¬ Q x a ∨ B x.1 a.2) by
        funext a; exact propext (not_and_or.trans (or_congr Iff.rfl not_not))]
    linarith only [show R.prob (fun a => ¬ Q x a ∨ B x.1 a.2) ≤ ε + f x from
      (R.prob_or _ _).trans (add_le_add_right (hq x hx) _)]
  rw [s.add,s.add,s.const] at hh
  have h₁ : s f ≤ _ := hi.exception h hl B
  change _ ≤ s g
  linarith only [hh,h₁,mul_le_of_le_one_left he hi.upper]

end Comparison.Depth
