import Recolor
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A small family of ternary maps for Section 6. A prescription is stored
as a subset and a total coloring, with irrelevant entries ignored. This
redundancy leads to at most 6^|K| prescriptions, still small enough for
a single-exponential family when |K| is polynomial in b.
-/
namespace Hazard.Recolor
noncomputable section
open Classical Finset

instance : Fintype Color where
  elems := {.A,.B,.U}
  complete x := by cases x <;> decide

@[simp] theorem color_card : Fintype.card Color = 3 := by decide

variable {K : Type} [Fintype K] {b : ℕ}
abbrev Request (K : Type) := Finset K × (K → Color)

def matchesOn (r : Request K) (f : K → Color) := ∀ x ∈ r.1, f x = r.2 x

/-- At least a fraction 3^(-2b) of the maps realize a given request.
Store the old colors at the overwritten positions to get an injection. -/
theorem density (r : Request K) (h : r.1.card ≤ 2*b) :
    Fintype.card (K → Color) ≤ (univ.filter (matchesOn r)).card * 3^(2*b) := by
  let repl (f : K → Color) := fun x => if x ∈ r.1 then r.2 x else f x
  have good (f : K → Color) : matchesOn r (repl f) := fun x hx => if_pos hx
  let g : (K → Color) → {f // matchesOn r f} × (↥r.1 → Color) :=
    fun f => (⟨repl f,good f⟩,fun x => f x.val)
  have ig : Function.Injective g := by
    intro f z e
    funext x
    by_cases hx : x ∈ r.1
    · exact congrFun (congrArg Prod.snd e) ⟨x,hx⟩
    · have h' : repl f x = repl z x := congrFun (congrArg (fun p => p.1.val) e) x
      simpa [repl,hx] using h'
  have bound := Fintype.card_le_of_injective g ig
  rw [Fintype.card_prod,Fintype.card_subtype,Fintype.card_fun (α := ↥r.1),color_card,Fintype.card_coe] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

theorem pick (S : Finset (Request K)) (h : ∀ r ∈ S, r.1.card ≤ 2*b) :
    ∃ f : K → Color, S.card ≤ 3^(2*b) * (S.filter fun r => matchesOn r f).card := by
  let score (f : K → Color) := (S.filter fun r => matchesOn r f).card
  haveI : Nonempty (K → Color) := ⟨fun _ => .U⟩
  obtain ⟨f,_,best⟩ := exists_max_image univ score univ_nonempty
  have swap : (∑ r ∈ S, (univ.filter (matchesOn r)).card) = ∑ g, score g := by
    simp only [score,card_filter]
    rw [sum_comm]
  refine ⟨f, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := K → Color))⟩
  calc
    _ = ∑ _ ∈ S, Fintype.card (K → Color) := by simp [Nat.mul_comm]
    _ ≤ ∑ r ∈ S, (univ.filter (matchesOn r)).card * 3^(2*b) :=
      sum_le_sum (fun r hr => density r (h r hr))
    _ = (∑ g, score g) * 3^(2*b) := by rw [← sum_mul,swap]
    _ ≤ (∑ _ : K → Color, score f) * 3^(2*b) :=
      Nat.mul_le_mul_right _ (sum_le_sum best)
    _ = _ := by simp only [sum_const,card_univ,smul_eq_mul,score]; ring

def missed (S : Finset (Request K)) (F : Finset (K → Color)) :=
  S.filter (fun r => ∀ f ∈ F, ¬ matchesOn r f)

private theorem round (n : ℕ) (S : Finset (Request K)) (h : ∀ r ∈ S, r.1.card ≤ 2*b) :
    ∃ F : Finset (K → Color), F.card ≤ n ∧
      (3^(2*b)+n) * (missed S F).card ≤ 3^(2*b) * S.card := by
  induction n generalizing S with
  | zero => exact ⟨∅,by simp [missed]⟩
  | succ n ih =>
    obtain ⟨f,score⟩ := pick S h
    let T := S.filter fun r => ¬ matchesOn r f
    obtain ⟨F,size,bound⟩ := ih T (fun r hr => h r (mem_filter.mp hr).1)
    have eq : missed S (insert f F) = missed T F := by
      ext r
      simp [missed,T,and_assoc]
    have part : (S.filter fun r => matchesOn r f).card + T.card = S.card :=
      filter_card_add_filter_neg_card_eq_card _
    have small : (missed T F).card ≤ S.card :=
      (card_filter_le _ _).trans (card_filter_le _ _)
    have scale := congrArg (fun q => 3^(2*b) * q) part
    dsimp only at scale
    rw [mul_add] at scale
    refine ⟨insert f F, (card_insert_le _ _).trans (by omega),?_⟩
    rw [eq,← add_assoc,add_mul _ 1,one_mul]
    omega

private theorem batches (n : ℕ) (S : Finset (Request K)) (h : ∀ r ∈ S, r.1.card ≤ 2*b) :
    ∃ F : Finset (K → Color), F.card ≤ n * 3^(2*b) ∧
      2^n * (missed S F).card ≤ S.card := by
  induction n generalizing S with
  | zero => exact ⟨∅,by simp [missed]⟩
  | succ n ih =>
    obtain ⟨F,size,l⟩ := round (3^(2*b)) S h
    have half : 2 * (missed S F).card ≤ S.card := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (3:ℕ)) (2*b))
      rw [← mul_assoc,mul_two]
      exact l
    obtain ⟨G,sz,k⟩ := ih (missed S F) (fun r hr => h r (mem_filter.mp hr).1)
    have eq : missed S (F ∪ G) = missed (missed S F) G := by
      ext r
      simp only [missed,mem_filter,mem_union]
      constructor
      · rintro ⟨hr,all⟩
        exact ⟨⟨hr,fun f hf => all f (Or.inl hf)⟩,fun g hg => all g (Or.inr hg)⟩
      · rintro ⟨⟨hr,hf⟩,hg⟩
        exact ⟨hr,fun a ha => ha.elim (hf a) (hg a)⟩
    refine ⟨F ∪ G, (card_union_le _ _).trans ?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [eq,pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left _ k).trans half

/-- The extra constant U map supplies the initial state. The estimate
is at most (96 b^5 + 1) 3^(2b) + 1 for the field sizes of Section 6. -/
theorem small_cover (K : Type) [Fintype K] (b : ℕ) :
    ∃ F : Finset (K → Color), (fun _ => Color.U) ∈ F ∧
      F.card ≤ (3 * Fintype.card K + 1) * 3^(2*b) + 1 ∧
      Covers b (fun j : ↥F => j.val) := by
  let S := (univ : Finset (Request K)).filter fun r => r.1.card ≤ 2*b
  have bound : S.card ≤ 2^(3 * Fintype.card K) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      color_card,← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨F,sz,h⟩ := batches (3 * Fintype.card K + 1) S
    (b := b) (fun r hr => (mem_filter.mp hr).2)
  have no : (missed S F).card = 0 := by
    by_contra! p
    have low := Nat.le_mul_of_pos_right (2^(3*Fintype.card K+1)) (Nat.pos_of_ne_zero p)
    have pos := pow_pos (by decide : 0 < (2:ℕ)) (3*Fintype.card K)
    have bad := (low.trans h).trans bound
    rw [pow_succ] at bad
    omega
  refine ⟨insert (fun _ => Color.U) F, mem_insert_self _ _,
    (card_insert_le _ _).trans (Nat.add_le_add_right sz _),?_⟩
  intro s hs p
  have mem : (s,p) ∈ S := mem_filter.mpr ⟨mem_univ _,hs⟩
  by_contra fail
  have left : (s,p) ∈ missed S F := by
    refine mem_filter.mpr ⟨mem,?_⟩
    intro f hf yes
    exact fail ⟨⟨f,mem_insert_of_mem hf⟩,yes⟩
  exact (not_lt.mpr no.le) (card_pos.mpr ⟨_,left⟩)

#print axioms density
#print axioms small_cover

end
end Hazard.Recolor
