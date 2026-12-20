import Rebalance
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I D C P : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype D] [Fintype P]
    {T d k n h B r a H p l g ell R : ℕ} {u : Fn J}
    {L : Scheme I J D C} {F : Finset (V J)}

structure Test (L : Scheme I J D C) (F : Finset (V J)) (B d h : ℕ) : Prop where
  binary : Binary F
  supports : ∃ opt, Supports F opt ∧ Exposes L F opt (grid B) d
  distance : Apart (nullspace L.H) h
  size : h ≤ Fintype.card I
  steps : d ≤ B

lemma support_exists {F : Finset (V J)} (ne : F.Nonempty) : ∃ opt, Supports F opt := by
  refine ⟨fun p => F.sup' ne (fun v => form v p),fun x => ⟨?_,?_⟩⟩
  · intro y hy
    exact le_sup' (fun v => form v x) hy
  obtain ⟨v,hv,e⟩ := exists_mem_eq_sup' ne (fun v => form v x)
  exact ⟨v,hv,e.symm⟩

lemma make_test {q : P → J} {bits : C → P → Bool}
    (hb : Binary F) (enc : Encoding L F q bits) (hh : ∀ i j, |L.H i j| ≤ H)
    (pin : L.pin = lockPrice q bits (lockSize J D H (grid B) d))
    (far : Apart (nullspace L.H) h) (size : h ≤ Fintype.card I) (steps : d ≤ B) :
    Test L F B d h := by
  obtain ⟨v,hv,_⟩ := enc.attains fun _ => false
  obtain ⟨opt,hs⟩ := support_exists (show F.Nonempty from ⟨v,hv⟩)
  exact ⟨hb,⟨opt,hs,expose L hb hs enc hh (grid_pos _) pin⟩,far,size,steps⟩

lemma Rational.pad (c : Rational J n l u) (hn : n ≤ p) : Rational J p l u := by
  induction hn with
  | refl => exact c
  | step _ ih => exact ih.up

variable [Nonempty I] {K : ℝ}

theorem Test.shallow (t : Test L F B d h)
    (hr : r ≤ B) (budget : depthCap J (10*p) ≤ B)
    (tail : 2*Fintype.card I*(r + 3*(10*p)) ≤ d*h)
    (space : Fintype.card C ≤ 2^a) (room : a+d+r ≤ Fintype.card I)
    (hk : 1 ≤ K) (hK : K ≤ tolerance B)
    (c : Rational J n l u) (small : n ≤ 10*p ∨ l ≤ 2^p) :
    Rate (fun z : Sample I D (grid B) d => Success F u K (point L z)) (4 / 2^r) := by
  obtain ⟨opt,hs,ex⟩ := t.supports
  obtain ⟨b,hb,tr⟩ := small.elim (fun h => (c.pad h).compile_depth)
    (fun h => c.compile_formula h)
  exact depth_test L t.binary hs ex t.distance t.size t.steps hr budget tail space room hk hK hb tr

theorem Test.shared (t : Test L F B d h)
    (rob : Robust (nullspace L.H) g ell R h)
    (par : Parameters (Fintype.card I) (Fintype.card C) h ell R g d r B k)
    (hk : 1 ≤ K) (hK : K ≤ tolerance B) (size : n ≤ B)
    (len : Fintype.card J ≤ B)
    {A : Set (Fn J)} (circuit : Shared J n k A) (out : u ∈ A) :
    Rate (fun z : Sample I D (grid B) d => Success F u K (point L z)) (4 / 2^r) := by
  obtain ⟨opt,hs,ex⟩ := t.supports
  exact Rate.grow (finite_shared L t.distance rob par.cost par.block par.price par.size t.binary hs ex
    (grid_pos B) hk (by unfold precision; positivity) (error_cap t.binary hs.ne hk hK size len)
    circuit out) (par.bound_le Fintype.card_pos size (circuit.forget.2.trans size))

theorem seeds (I D : Type) [Nonempty I] (B d : ℕ) : Nonempty (Sample I D (grid B) d) := by
  exact ⟨((fun _ => Classical.arbitrary I,fun _ => false),
    (fun _ => ⟨0,Nat.mul_pos (grid_pos B) (upos (grid_pos B) _ _)⟩),
    (fun j => ⟨0,lpos (grid_pos B) j⟩),fun _ => ⟨0,grid_pos B⟩)⟩

theorem fails_some {X : Type} [Fintype X] [Nonempty X] {P : X → Prop}
    (e : Rate P (4 / 2^r)) (big : 3 ≤ r) : ∃ z, ¬P z := by
  by_contra! h
  unfold Rate ntrue at e
  simp only [if_pos (h _),sum_const,card_univ,nsmul_eq_mul] at e
  have b := le_of_mul_le_mul_left e (show (0:ℝ) < Fintype.card X by
    exact_mod_cast Fintype.card_pos)
  rw [le_div_iff₀ (by positivity)] at b
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) big]

#print axioms Test.shallow
#print axioms Test.shared
end
end Astra.Finite
