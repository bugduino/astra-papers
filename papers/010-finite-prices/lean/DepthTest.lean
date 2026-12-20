import Shape
import Reduction
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I D C P : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype D]
    {l : Tape (Option J) (V J)} {T d k n h B r a : ℕ}

variable (L : Scheme I J D C)

theorem shallow_clean [Nonempty I]
    (far : Apart (nullspace L.H) h) (size : h ≤ Fintype.card I)
    {f : Family J} (sh : Shape n f l) (hp : 0 < T) (d : ℕ) :
    Rate (fun z : Sample I D T d => ¬BadRoot L l z ∧ ¬BadStep L l z ∧ Answer L f z)
      (budgetRate (Fintype.card I) d (Fintype.card C) 0 (3*n) 1 h) := by
  refine by_right (fun rest => ?_)
  let b := rest.1
  let e := rest.2.1
  let w := rest.2.2
  unfold Rate budgetRate
  rw [show (Fintype.card (Play I d) : ℝ) =
    (Fintype.card I : ℝ)^d * 2^(Fintype.card I) by
      simp [Play,Fintype.card_prod,Fintype.card_fun],
    mul_div_cancel₀ _ (by have := Fintype.card_pos (α:=I); positivity)]
  let leaf := regularLeaf (l:=l) L.ix L.H (center L b)
    (testAt L.ix (center L b) e) sign (U T d 0) (scale T)
  have past := regular_path (l:=l) L.report L.ix L.H (center L b)
    (testAt L.ix (center L b) e) (test_causal L.ix (center L b) e)
    sign sign_ne (U T d 0) (scale T)
  let ok (p : Play I d) := ¬BadRoot L l (p,rest) ∧ ¬BadStep L l (p,rest) ∧ Answer L f (p,rest)
  have out : ∀ a y, ok (a,y) → ∃ x ∈ leaf a (label L.report a y), part L.ix f x = word y := by
    intro a y good
    have hh := boxes hp L.ix L.inj (center L b) e a y (L.report y) w
    exact ⟨_,⟨⟨of_not_not good.1,hh.1⟩,
      fun j => ⟨of_not_not (fun o => good.2.1 ⟨j,o⟩),hh.2 j⟩⟩,good.2.2⟩
  have t := shallow_rare far size word word_inj (sh.tree L.ix) (label L.report) leaf past ok out
  simpa [totalLarge,Fintype.card_fun] using t

theorem depth_test [Nonempty I] {F : Finset (V J)} (hb : Binary F)
    {opt : Fn J} (hs : Supports F opt)
    (ex : Exposes L F opt (grid B) d)
    (far : Apart (nullspace L.H) h) (size : h ≤ Fintype.card I)
    (steps : d ≤ B) (hr : r ≤ B) (budget : depthCap J n ≤ B)
    (tail : 2*Fintype.card I*(r + 3*n) ≤ d*h)
    (space : Fintype.card C ≤ 2^a) (room : a+d+r ≤ Fintype.card I)
    {K : ℝ} (hk : 1 ≤ K) (hK : K ≤ tolerance B)
    {f : Family J} {u : Fn J} (tree : Built n f) (tr : Tracks n u f) :
    Rate (fun z : Sample I D (grid B) d => Success F u K (point L z)) (4 / 2^r) := by
  obtain ⟨l,sh⟩ := tree
  have hn : n ≤ B := le_trans (by unfold depthCap; nlinarith) budget
  have len : Fintype.card J ≤ B := le_trans (by unfold depthCap; nlinarith) budget
  have sm : ∀ t ∈ l, Small B t.z := fun t ht =>
    (sh.wires _ ht).2.small.up ((space_cap _ _).trans budget)
  have reg : ∀ t ∈ l, Regular n t.z := fun t ht => (sh.wires _ ht).1
  have cnt : l.length ≤ 2^B :=
    (Nat.le_succ _).trans (sh.count.trans (Nat.pow_le_pow_right (by decide) hn))
  have hp := grid_pos B
  have e0 := first_error L sm reg cnt hp d
  have e1 := step_error L sm reg cnt hp d
  have e2 := final_error L hb hs ex (sh.split.small.up ((space_cap _ _).trans budget))
    tr hp hk (by unfold precision; positivity) (error_cap hb hs.ne hk hK hn len)
  have q := shallow_clean L far size sh hp d
  let P (z : Sample I D (grid B) d) := Success F u K (point L z)
  have last := Rate.union (P:=fun z => P z ∧ ¬BadRoot L l z ∧ ¬BadStep L l z)
    (fun z v => by by_cases u1 : Answer L f z
                   · exact .inr ⟨v.2.1,v.2.2,u1⟩
                   · exact .inl ⟨v.1,u1⟩) e2 q
  have rest := Rate.union (P:=fun z => P z ∧ ¬BadRoot L l z)
    (fun z v => or_iff_not_imp_left.mpr fun h => ⟨v.1,v.2,h⟩) e1 last
  refine (Rate.union (P:=P) (fun z v => or_iff_not_imp_left.mpr fun h => ⟨v,h⟩) e0 rest).grow ?_
  rw [le_div_iff₀ (by positivity)]
  have he := budget_tail (d:=d) (ell:=1) (k:=3*n) (g:=0) (r:=r) Fintype.card_pos size
    (by simpa using tail) space (by simpa using room)
  linarith [loss_tail hn (le_refl B) steps hr,jitter_tail (le_refl B) hr]

#print axioms depth_test
end
end Astra.Finite
