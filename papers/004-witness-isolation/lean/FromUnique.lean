import IsolationList
namespace Iso
noncomputable section
open Finset

def PromiseCircuits :=
  ∃ p : ℕ → ℕ, Poly p ∧ ∀ (P J : Type) [Fintype P] [Fintype J] [DecidableEq J]
    (L : ℕ) (h : V P × V J → Bool), Fintype.card P ≤ L → Fintype.card J ≤ L →
    Sig (reads P J) L h →
    ∃ f : V P → Bool, Sig (ports id) (p L) f ∧ Separates h f

def decideCost (p : ℕ → ℕ) (L : ℕ) :=
  repetitions L L*(p (hashCost L L)+1+1)+1

theorem poly_decide {p : ℕ → ℕ} (h : Poly p) : Poly (decideCost p) := by
  have hc : Poly (fun L => hashCost L L) := by
    unfold hashCost
    repeat' first | exact Poly.input | apply Poly.const | apply Poly.plus | apply Poly.times
  have hp := h.comp hc
  unfold decideCost repetitions
  repeat' first | exact hp | exact Poly.input | apply Poly.const | apply Poly.plus | apply Poly.times

theorem fromUnique (u : PromiseCircuits) : Projection := by
  classical
  obtain ⟨p,hp,hu⟩ := u
  refine ⟨decideCost p,poly_decide hp,?_⟩
  intro P J _ _ _ L h ha hd hh
  let S (x : V P) := Finset.univ.filter (solution h x)
  let Y := {x : V P // (S x).Nonempty}
  have hc : Fintype.card Y ≤ 2^L := by
    apply (Fintype.card_subtype_le _).trans
    simp only [V,Fintype.card_fun,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) ha
  obtain ⟨tests,good⟩ := hash_list (fun y : Y => S y.val) (fun y => y.property) hc
  have cheap (i) : Sig (reads P J) (hashCost L L) (hashed h (tests i)) := by
    apply (hashed_small h hh _).allow
    unfold hashCost
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _) _)) _) _
  have ge : L ≤ hashCost L L := by unfold hashCost; omega
  choose f hf hs using fun i => hu P J (hashCost L L) (hashed h (tests i))
    (ha.trans ge) (hd.trans ge) (cheap i)
  have he (x : V P) (i) (z : V J) :
      z ∈ slice (S x) (tests i) ↔ solution (hashed h (tests i)) x z := by
    simp [slice,S,solution,hashed,accepts]
  refine ⟨_,(any_signals f hf).allow ?_,fun x => ?_⟩
  · rw [Fintype.card_fin]; unfold decideCost repetitions
    have hm := Nat.mul_le_mul_left 16 (Nat.add_le_add_right hd 2)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm))) _
  · rw [decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi⟩
      by_contra! hno
      have hn : No (hashed h (tests i)) x := by
        intro z hz
        exact hno z (mem_filter.mp (mem_filter.mp ((he x i z).mpr hz)).1).2
      rw [(hs i).2 x hn] at hi
      contradiction
    · rintro ⟨z,hz⟩
      have hne : (S x).Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
      obtain ⟨i,hi⟩ := good ⟨x,hne⟩
      refine ⟨i,(hs i).1 x ?_⟩
      have hy : (slice (S x) (tests i)).card = 1 := hi
      rw [singleton_iff] at hy
      simp only [he] at hy
      exact hy

end
end Iso
