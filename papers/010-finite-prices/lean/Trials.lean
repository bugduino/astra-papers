import FinalBox
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

def Rate (P : X → Prop) (b : ℝ) := ntrue P ≤ (Fintype.card X:ℝ) * b

lemma by_left {P : X × Y → Prop} {b : ℝ} (f : ∀ x, Rate (fun y => P (x,y)) b) :
    Rate P b := by
  unfold Rate
  rw [ntrue_product]
  have h := sum_le_sum (s:=univ) (f:=fun x => ntrue fun y => P (x,y))
    (g:=fun _ => (Fintype.card Y:ℝ) * b) (fun x _ => f x)
  simpa [Fintype.card_prod,mul_assoc] using h

lemma by_right {P : X × Y → Prop} {b : ℝ} (f : ∀ y, Rate (fun x => P (x,y)) b) :
    Rate P b := by
  unfold Rate
  rw [ntrue_product]
  unfold ntrue
  rw [sum_comm]
  have h := sum_le_sum (s:=univ) (f:=fun y => ntrue fun x => P (x,y))
    (g:=fun _ => (Fintype.card X:ℝ) * b) (fun y _ => f y)
  simpa [ntrue,Fintype.card_prod,mul_assoc,mul_left_comm] using h

lemma Rate.union {P A B : X → Prop} {a b : ℝ} (f : ∀ x, P x → A x ∨ B x)
    (u : Rate A a) (v : Rate B b) : Rate P (a+b) := by
  unfold Rate
  rw [mul_add]
  exact (ntrue_union f).trans (add_le_add u v)

lemma Rate.grow {P : X → Prop} {a b : ℝ} (h : Rate P a) (e : a ≤ b) : Rate P b :=
  le_trans h (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

lemma Rate.pull {P : X → Prop} {b : ℝ} (e : Y ≃ X)
    (h : Rate P b) : Rate (fun y => P (e y)) b := by
  unfold Rate ntrue at *
  rw [Fintype.card_congr e,Equiv.sum_comp e (fun x => if P x then (1:ℝ) else 0)]
  exact h

lemma Rate.one {P : (Unit → X) → Prop} {b : ℝ} (h : Rate P b) :
    Rate (fun x => P (fun _ => x)) b :=
  h.pull (Equiv.funUnique Unit X).symm

lemma Rate.coord {D : Type} [DecidableEq D] [Fintype D] {W : D → Type} [∀ i, Fintype (W i)]
    (i : D) (hp : 0 < Fintype.card (W i))
    {P : (∀ j, W j) → Prop} {b : ℝ}
    (h : ∀ x, Rate (fun r => P (Function.update x i r)) b) :
    Rate P b := by
  have t := slice i P h
  have hp' : (0:ℝ) < Fintype.card (W i) := by exact_mod_cast hp
  exact le_of_mul_le_mul_right (t.trans (le_of_eq (by ring))) hp'

variable {J I C : Type} [Fintype J] {T d n k : ℕ} {l : Tape (Option J) (V J)}

def loss (n k T : ℕ) := (2:ℝ)^k*2^k*2^k*((2*2^(n+1)+1)/T)
lemma loss_scale (n k : ℕ) (hp : 0 < T) {U : ℕ} (hu : 0 < U) :
    boxError n k (T*U) U ≤ loss n k T := by
  unfold boxError loss
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : (0:ℝ) < T := by exact_mod_cast hp
  have hs : (1:ℝ) ≤ U := by exact_mod_cast hu
  rw [Nat.cast_mul,div_le_div_iff₀ (by positivity) ht]
  nlinarith [mul_le_mul_of_nonneg_left hs ht.le]

def disrupted (l : Tape (Option J) (V J)) (ix : I → J) (center : C → V J)
    (a : Fin d → I) (y : I → Bool) (c : C) (e : Amps T d) :=
  ∃ j, ¬Clean l (direction ix (a j) (sign (y (a j)))) (scale T j)
    (testAt ix center e a (y ∘ a) c j)

theorem later [Fintype I] (sm : ∀ t ∈ l, Small k t.z) (reg : ∀ t ∈ l, Regular n t.z) (len : l.length ≤ 2^k)
    (hp : 0 < T) (ix : I → J) (center : C → V J)
    (a : Fin d → I) (y : I → Bool) (c : C) :
    Rate (disrupted (T:=T) l ix center a y c) (d * loss n k T) := by
  let bad (j : Fin d) (e : Amps T d) := ¬Clean l (direction ix (a j) (sign (y (a j))))
    (scale T j) (testAt ix center e a (y ∘ a) c j)
  have each (j : Fin d) : Rate (bad j) (loss n k T) := by
    refine Rate.coord (W:=fun j : Fin d => Fin (level T j)) j
      (by simpa using lpos hp j) (fun e => ?_)
    let base := before ix center e a (y ∘ a) c j.val +
      (level T j:ℝ) • axis (ix (a j)) (sign (y (a j)))
    have hh := clean_count sm reg len base _ (direction_integral ix (a j) (y (a j)))
      (lpos hp j) (s:=scale T j) (by unfold scale; positivity)
    have rr := Rate.grow (a:=boxError n k (level T j) (scale T j)) (b:=loss n k T) (P:=fun z : Unit → Fin (level T j) => ¬Clean l (direction ix (a j) (sign (y (a j))))
      (scale T j) (draw base (direction ix (a j) (sign (y (a j)))) z))
      hh (loss_scale n k hp (upos hp d (j.val+1)))
    simpa only [bad,test_slice,base,Function.comp_apply] using rr.one
  unfold Rate
  have hc := union_count univ bad (P:=disrupted (T:=T) l ix center a y c)
    (fun e ⟨j,h⟩ => ⟨j,mem_univ _,h⟩) (fun j _ => (show ntrue (bad j) ≤ _ from
      (each j : ntrue (bad j) ≤ (Fintype.card (Amps T d):ℝ)*loss n k T)))
  simpa [mul_assoc,mul_left_comm] using hc
end
end Astra.Finite
