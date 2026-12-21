import FixedRows
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α : Type} {Γ : Ctx α} {n i d t : α → ℕ}
  {I D J : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (D x)] [∀ x, Fintype (I x)]

lemma Fast.bit (u : Fast Γ n) (h : Fast Γ i) (s : Small Γ i) :
    Fast Γ (fun x => Radix.key Bool ((n x).testBit (i x))) := by
  have q := ((u.div ((Fast.num 2).power h s)).mod (.num 2)).eq (.num 1)
  apply (q.select (.num (Radix.key Bool true)) (.num (Radix.key Bool false))).congr
  intro x; rw [Nat.testBit_to_div_mod]
  by_cases e : n x / 2^i x % 2 = 1 <;> simp [e]

lemma sumGroup {A B : Type} [Fintype A] (G : Groups A B) (v : A → Bool) (j : B) :
    sumBits G v j = ∑ i, if v i then groupInts G j i else 0 := by
  rw [sumBits,card_filter,←Finset.sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ G j)
    (f:=fun i => if v i then groupInts G j i else 0) (by
      intro i _ h
      by_contra e
      simp [groupInts,e] at h)]
  simp only [filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun i h => by simp [groupInts,h]

theorem groupReport {G : ∀ x, Groups (I x) (D x)} {v : ∀ x, I x → Bool}
    {j : ∀ x, D x × Fin 15}
    (m : Domain Γ I) (row : RowTime Γ (fun x => groupInts (G x)))
    (y : Fast Γ (fun x => Radix.key _ (v x))) (k : Fast Γ (fun x => Radix.key _ (j x))) :
    Fast Γ (fun x => Radix.key Bool (pack 15 (sumBits (G x) (v x) (j x).1) (j x).2)) := by
  have w := Fast.parts (v:=j) k (.num _)
  have f : Fast Γ (fun x => sumBits (G x) (v x) (j x).1) := by
    simp only [sumGroup]
    apply m.natSum
    intro β Δ g e i a
    have read := Fast.entry (v:=fun z => v (g z)) (i:=i) (e.fast y) a
      (e.fast m.length) (e.small m.bound) (.num 2)
    have test : Test Δ (fun z => v (g z) (i z) = true) :=
      (read.eq (.num (Radix.key _ true))).iff fun _ => (Radix.inj Bool).eq_iff
    apply (test.select (row e (fun z => (j (g z)).1) (e.fast w.1) i a) (.num 0)).congr
    intro z; by_cases q : v (g z) (i z) = true <;> simp [q]
  exact f.bit (i:=fun x => (j x).2.val) w.2 ((Small.num 15).mono fun x => (j x).2.isLt.le)

omit [∀ x, Radix (D x)] in
lemma Fast.lock [∀ x, Fintype (J x)] [∀ x, Fintype (D x)] {H : α → ℕ}
    (a : Fast Γ (fun x => Fintype.card (J x))) (b : Fast Γ (fun x => Fintype.card (D x)))
    (h : Fast Γ H) (u : Fast Γ t) (v : Fast Γ d) (s : Small Γ d) :
    Fast Γ (fun x => lockSize (J x) (D x) (H x) (t x) (d x)) := by
  have r := (((Fast.num 4).mul u).power v s).mul ((Fast.num 8).mul u)
  exact (((Fast.num 2).mul a).mul (r.add (b.mul ((u.mul r).mul h)))).add (.num 1)

lemma keyInl {A B : Type} [Radix A] [Radix B] (x : A) :
    Radix.key (A ⊕ B) (.inl x) = Radix.key A x := by
  change (finSumFinEquiv (Sum.inl (Radix.code x) : Fin (Radix.size A) ⊕ Fin (Radix.size B))).val = _
  rw [finSumFinEquiv_apply_left]; rfl
lemma keyInr {A B : Type} [Radix A] [Radix B] (x : B) :
    Radix.key (A ⊕ B) (.inr x) = Radix.size A + Radix.key B x := by
  change (finSumFinEquiv (Sum.inr (Radix.code x) : Fin (Radix.size A) ⊕ Fin (Radix.size B))).val = _
  rw [finSumFinEquiv_apply_right]; rfl

#print axioms groupReport
end
end PriceTime
