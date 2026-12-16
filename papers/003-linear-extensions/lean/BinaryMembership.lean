import RawThreshold

/-! Membership for both order questions on the original binary model.
The target family depends on the question only. It also works for
strings that do not encode an instance. -/
namespace Study003.Language
open Tape Uniform Stream.Matrix Representation Domain

theorem membership (t : Test) (m : Mode) : balanced m (yes t m) := by
  obtain ⟨p,h,_,ok⟩ := Stacks.raw_family t
  exact ⟨p,fun l => by rw [h]; exact Nat.succ_pos _,ok m⟩

theorem pair_membership (t : Test) (m : Mode) : source m (yes t m) :=
  to_source (membership t m)

theorem precise (t : Test) :
    ∃ p : Family, p.width = coins ∧
      (∀ xs, (p.accepted xs : ℤ) - (2^(Uniform.width xs.length) : ℕ) = difference xs t) ∧
      (∀ xs, ¬ Good xs → p.accepted xs + 1 = 2^(Uniform.width xs.length)) ∧
      ∀ m xs, yes t m xs ↔ compare m (2*p.accepted xs) (2^p.width xs.length) := by
  obtain ⟨p,h,eq,ok⟩ := Stacks.raw_family t
  refine ⟨p,h,fun xs => by rw [eq,bias],?_,ok⟩
  intro xs bad
  have H := bias t xs
  rw [invalid_gap xs bad] at H
  rw [eq]
  omega

/-- Composition with the measured reduction. The bound here is still
on the compiler's charged operations and output length. -/
theorem transfer (t : Test) :
    ∃ p : Family, p.width = coins ∧
      ∀ (m : Mode) (L : List Bool → Prop), balanced m L →
      ∃ a b : Program, Poly (Stream.Matrix.limit a b) ∧
        Poly (fun n => bitCost (a.family.vertices b.family n)) ∧
        ∀ xs, work a b xs ≤ Stream.Matrix.limit a b xs.length ∧
          (build a b xs).length ≤ bitCost (a.family.vertices b.family xs.length) ∧
          Target (build a b xs) (a.family.vertices b.family xs.length)
            (a.family.accepted xs = b.family.accepted xs)
            (a.family.accepted xs > b.family.accepted xs) ∧
          Good (build a b xs) ∧
          (L xs ↔ yes t m (build a b xs)) ∧
          (L xs ↔ compare m (2*p.accepted (build a b xs)) (2^p.width (build a b xs).length)) := by
  obtain ⟨p,h,_,ok⟩ := Stacks.raw_family t
  refine ⟨p,h,fun m L hL => ?_⟩
  obtain ⟨a,b,hp,hq,g⟩ := balanced_reduction hL
  refine ⟨a,b,hp,hq,fun xs => ?_⟩
  obtain ⟨hw,hl,ht,hg,he⟩ := g xs
  exact ⟨hw,hl,ht,hg,(he t).1,(he t).1.trans (ok m _)⟩

#print axioms membership
#print axioms precise
#print axioms transfer

end Study003.Language
