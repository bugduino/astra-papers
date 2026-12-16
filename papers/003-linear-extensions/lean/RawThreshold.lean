import ReaderPrefix

/-! A fixed binary single-tape family on the unmodified initial tape.
For each witness the machine reaches the Boolean result of the original
experiment. Reversal compensates for pushing the bits as they arrive. -/
namespace Study003.Stacks
open Tape Bounded Uniform Representation Gates Register
open scoped Classical

theorem reversed (c : CoinCode) :
    ∃ (p : Checker) (t : ℕ → ℕ), Poly t ∧
      ∀ xs w : Bits, ∃ r, r ≤ t (xs.length+w.length) ∧
        p.Runs (encode (xs.reverse,w.reverse)) r (fun _ => [(c.play xs w).value]) := by
  obtain ⟨o,q,hq,⟨p,hp⟩,h⟩ := (Fast.rev.par Fast.rev).trans (play c)
  refine ⟨p,_,(Poly.const 5).mul hq,fun xs w => ?_⟩
  obtain ⟨r,mr,hr⟩ := hp (xs.reverse,w.reverse)
  rw [(h (xs.reverse,w.reverse)).1] at hr
  simp only [List.reverse_reverse] at hr
  have H := mr.trans (Nat.mul_le_mul_left _ (h (xs.reverse,w.reverse)).2.1)
  simp only [szP,szL,List.length_reverse] at H
  exact ⟨r,H,hr⟩

theorem raw_verifier (test : Test) :
    ∃ (s : ℕ) (b : Machine s) (c : ℕ → ℕ), Poly c ∧
      ∀ (xs : Bits) (x : Env (Language.coins xs.length)),
        accepts b (c xs.length) (load xs (Language.coins xs.length)) x ↔
          Language.trial test xs x = true := by
  obtain ⟨p,t,ht,h⟩ := reversed (coinsFor test)
  apply Feed.compile (Feed.Reader.machine p) Language.coins _
    (Feed.Reader.duration_poly (substPoly ht (Poly.id.add Language.poly_coins)))
    (Language.trial test)
  intro xs x
  obtain ⟨r,lim,ok⟩ := h xs (List.ofFn x)
  rw [List.length_ofFn] at lim
  rw [coins_eq] at ok
  refine ⟨_,?_,Feed.Reader.load List.length_ofFn ok⟩
  dsimp only [Feed.Reader.duration]
  gcongr

theorem raw_family (test : Test) :
    ∃ p : Family, p.width = Language.coins ∧
      (∀ xs, p.accepted xs = Language.votes test xs) ∧
      ∀ (mode : Language.Mode) (xs : Bits), Language.yes test mode xs ↔
        Language.compare mode (2*p.accepted xs) (2^p.width xs.length) := by
  obtain ⟨s,b,c,hc,h⟩ := raw_verifier test
  let p : Family := ⟨s,b,Language.coins,c,Language.poly_coins,hc⟩
  have votes (xs : Bits) : p.accepted xs = Language.votes test xs := by
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (h xs)
  refine ⟨p,rfl,votes,fun mode xs => ?_⟩
  rw [votes]
  exact Language.majority test mode xs

#print axioms raw_verifier
#print axioms raw_family

end Study003.Stacks
