import StackVerifier
import RegisterHalt

/-! A single binary-tape computation for the two stack verifiers,
starting at the encoded column layout. The width and the clock are
polynomials of the input length, the same for all choices of coins. -/
namespace Study003.Stacks
open Tape Bounded Uniform Representation Gates Register
open scoped Classical

abbrev Checker := Box (Unit ⊕ Unit) Unit

def initialStacks (p : Checker) (xs w : Bits) : Sweep.Stacks p.R :=
  p.initial (encode (xs,w))

theorem fits (p : Checker) (xs w : Bits) :
    Sweep.Fits (initialStacks p xs w) (xs.length+w.length) := by
  intro i
  change (fromSlot (encode (xs,w)) (p.load i)).length ≤ _
  rcases p.load i with (_ | (_ | _))
  · exact Nat.zero_le _
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

noncomputable def workTape (p : Checker) (xs w : Bits) :=
  p.verifier.setup (p.verifier.initial,initialStacks p xs w) (xs.length+w.length)

theorem compile_play (c : CoinCode) :
    ∃ (p : Checker) (t : ℕ → ℕ), Poly t ∧
      ∀ xs w : Bits, ∃ r, r ≤ t (xs.length+w.length) ∧
        p.Runs (encode (xs,w)) r (fun _ => [(c.play xs w).value]) := by
  obtain ⟨o,q,hq,⟨p,hp⟩,h⟩ := play c
  refine ⟨p,_,(Poly.const 5).mul hq,fun xs w => ?_⟩
  obtain ⟨r,mr,hr⟩ := hp (xs,w)
  rw [(h (xs,w)).1] at hr
  exact ⟨r,mr.trans (Nat.mul_le_mul_left _ (h (xs,w)).2.1),hr⟩

def good {n : ℕ} (p : Checker) (m : Machine n) (clock : ℕ → ℕ)
    (xs w : Bits) : Prop :=
  ((Tape.tick m)^[clock xs.length] ⟨m.start,workTape p xs w⟩).state = m.accept

theorem prepared (c : CoinCode) :
    ∃ (p : Checker) (n : ℕ) (m : Machine n) (clock : ℕ → ℕ), Poly clock ∧
      ∀ xs w : Bits, w.length = Language.coins xs.length →
        (good p m clock xs w ↔ (c.play xs w).value = true) := by
  obtain ⟨p,t,ht,hp⟩ := compile_play c
  obtain ⟨n,m,hm⟩ := p.verifier.compile
  have cap := Poly.id.add Language.poly_coins
  refine ⟨p,n,m,_,Sweep.Processor.cost_poly p.R cap
    ((substPoly ht cap).add (.const 1)),fun xs w hw => ?_⟩
  obtain ⟨r,mr,hr⟩ := hp xs w
  have H := hm _ _ (t (xs.length+w.length)+1) (fits p xs w)
  unfold good
  dsimp only
  rw [← hw]
  exact H.trans (p.answer hr mr)

/-- Preserve each individual witness and hence the exact two threshold
tests on prepared stacks. RawThreshold starts with the original input. -/
theorem threshold (t : Test) :
    ∃ (p : Checker) (n : ℕ) (m : Machine n) (clock : ℕ → ℕ), Poly clock ∧
      ∀ (mode : Language.Mode) (xs : Bits),
        Language.yes t mode xs ↔ Language.compare mode
          (2 * Fintype.card {u : Env (Language.coins xs.length) //
            good p m clock xs (List.ofFn u)}) (2^Language.coins xs.length) := by
  obtain ⟨p,n,m,tau,ht,h⟩ := prepared (coinsFor t)
  refine ⟨p,n,m,tau,ht,fun mode xs => ?_⟩
  have eq : Fintype.card {u : Env (Language.coins xs.length) //
      good p m tau xs (List.ofFn u)} = Language.votes t xs := by
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun u =>
      (h xs (List.ofFn u) List.length_ofFn).trans (iff_of_eq (congrArg (· = true) (coins_eq xs t u))))
  rw [eq]
  exact Language.majority t mode xs

#print axioms prepared
#print axioms threshold

end Study003.Stacks
