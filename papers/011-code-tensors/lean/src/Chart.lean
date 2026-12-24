import SliceMatrix
import ContractRows

/-! A chart names the positions of every row in a recursive fourth
moment. Both sides of the flattening stay nonempty. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate
variable {R Q X Y : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
variable {n : ℕ}

def removeFirst (J : Fin (n+1) ↪ R) : Fin n ↪ R :=
  ⟨fun i => J i.succ,fun _ _ h => Fin.succ_injective _ (J.injective h)⟩

omit [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] in
theorem readFirst (J : Fin (n+1) ↪ R) (a : R → Q) (b : Q) (t : Fin n → Q) :
    a ∘ J = Mask.push b t ↔ a (J 0) = b ∧ a ∘ removeFirst J = t := by
  constructor
  · intro h
    exact ⟨by simpa [Mask.push] using congrFun h 0,
      funext fun i => by simpa [Mask.push,removeFirst] using congrFun h i.succ⟩
  · rintro ⟨h0,hs⟩
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [Mask.push] using h0
    · simpa [Mask.push,removeFirst] using congrFun hs k

variable {K L P : Finset R} {i : R}

def addPosition (e : X ≃ (K → Q)) (hi : i ∉ K) : X × Q ≃ (↥(insert i K) → Q) :=
  ((Equiv.prodComm X Q).trans ((Equiv.refl Q).prodCongr e)).trans
    (Equiv.ofBijective _ (peel_bijective hi)).symm

def addPin (a : P → Q) (hi : i ∉ P) (b : Q) : ↥(insert i P) → Q :=
  (Equiv.ofBijective _ (peel_bijective hi)).symm (b,a)

omit [Fintype R] [DecidableEq Q] in
theorem readMore (a : K → Q) (hi : i ∉ K) (b : Q) (w : R → Q) :
    readRows (insert i K) w = addPin a hi b ↔ w i = b ∧ readRows K w = a := by
  unfold addPin
  rw [Equiv.eq_symm_apply]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

omit [Fintype R] [DecidableEq Q] in
theorem readMore' (e : X ≃ (K → Q)) (hi : i ∉ K) (x : X × Q) (w : R → Q) :
    readRows (insert i K) w = addPosition e hi x ↔ w i = x.2 ∧ readRows K w = e x.1 :=
  readMore (e x.1) hi x.2 w

structure Chart (I K L P : Finset R) (J : Fin n ↪ R) (r : ℕ) : Prop where
  kp : Disjoint K P
  lp : Disjoint L P
  ip : Disjoint I P
  ki : Disjoint K I
  li : Disjoint L I
  kl : Disjoint K L
  fresh : ∀ i, J i ∉ I ∧ J i ∉ P ∧ J i ∉ K ∧ J i ∉ L
  nonemptyK : 1 ≤ K.card
  nonemptyL : 1 ≤ L.card
  size : K.card + L.card + P.card + I.card + n = 2*r
  room : P.card+n < r

namespace Chart
variable {I : Finset R} {r : ℕ} {J : Fin (n+1) ↪ R}
omit [Fintype R] in
theorem left (h : Chart I K L P J r) : Chart I (insert (J 0) K) L P (removeFirst J) r := by
  obtain ⟨hi,hp,hk,hl⟩ := h.fresh 0
  refine ⟨disjoint_insert_left.mpr ⟨hp,h.kp⟩,h.lp,h.ip,disjoint_insert_left.mpr ⟨hi,h.ki⟩,
    h.li,disjoint_insert_left.mpr ⟨hl,h.kl⟩,?_,?_,h.nonemptyL,?_,?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := h.fresh i.succ
    exact ⟨a,b,fun e => (mem_insert.mp e).elim (fun he => Fin.succ_ne_zero i (J.injective he)) c,d⟩
  · rw [card_insert_of_not_mem hk]; omega
  · rw [card_insert_of_not_mem hk]; have := h.size; omega
  · have := h.room; omega

omit [Fintype R] in
theorem right (h : Chart I K L P J r) : Chart I K (insert (J 0) L) P (removeFirst J) r := by
  obtain ⟨hi,hp,hk,hl⟩ := h.fresh 0
  refine ⟨h.kp,disjoint_insert_left.mpr ⟨hp,h.lp⟩,h.ip,h.ki,disjoint_insert_left.mpr ⟨hi,h.li⟩,
    disjoint_insert_right.mpr ⟨hk,h.kl⟩,?_,h.nonemptyK,?_,?_,?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := h.fresh i.succ
    exact ⟨a,b,c,fun e => (mem_insert.mp e).elim (fun he => Fin.succ_ne_zero i (J.injective he)) d⟩
  · rw [card_insert_of_not_mem hl]; omega
  · rw [card_insert_of_not_mem hl]; have := h.size; omega
  · have := h.room; omega

omit [Fintype R] in
theorem fixed (h : Chart I K L P J r) : Chart I K L (insert (J 0) P) (removeFirst J) r := by
  obtain ⟨hi,hp,hk,hl⟩ := h.fresh 0
  refine ⟨disjoint_insert_right.mpr ⟨hk,h.kp⟩,disjoint_insert_right.mpr ⟨hl,h.lp⟩,
    disjoint_insert_right.mpr ⟨hi,h.ip⟩,h.ki,h.li,h.kl,?_,h.nonemptyK,h.nonemptyL,?_,?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := h.fresh i.succ
    exact ⟨a,fun e => (mem_insert.mp e).elim (fun he => Fin.succ_ne_zero i (J.injective he)) b,c,d⟩
  · rw [card_insert_of_not_mem hp]; have := h.size; omega
  · rw [card_insert_of_not_mem hp]; have := h.room; omega

end Chart
end Candidate
