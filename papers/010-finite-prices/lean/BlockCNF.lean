import CheckBlocks
namespace Astra.Build
noncomputable section
open Classical Finset Finite CNF
variable {I Y C : Type} [Fintype I] [Fintype Y] [Radix I] [Radix Y]
  {l d n : ℕ} {g : BitVec I → BitVec Y}

def Block.pull {X Z : Type} {f : X → BitVec I} {u : X → BitVec Y}
    (b : Block f u d) (p : Z → X) : Block (f ∘ p) (u ∘ p) d :=
  ⟨b.steps,b.clauses,b.read,fun z => b.existsRun (p z),fun z => b.sound (p z)⟩

def clauseIndex (Y : Type) [Fintype Y] [Radix Y] (d : ℕ) :
    Fin (d+Fintype.card Y) ≃ Fin d ⊕ Y :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Radix.enum Y).symm)

def formula (v : Block id g d) (a : (I ⊕ Fin d) ↪ Fin n)
    (b : BitVec Y) : Formula n (d+Fintype.card Y) :=
  Sum.elim (fun i => rename a (v.clauses i))
    (fun j _ => (!b j,a (v.read j))) ∘ clauseIndex Y d

lemma matches_formula (v : Block id g d) (a : (I ⊕ Fin d) ↪ Fin n)
    (b : BitVec Y) (x : BitVec I) :
    (∃ z, Satisfies (formula v a b) z ∧ z ∘ (a ∘ Sum.inl) = x) ↔ g x = b := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hc (j) : Holds (Sum.elim (fun i => rename a (v.clauses i))
        (fun j _ => (!b j,a (v.read j))) j) z := by
      have hh := hz ((clauseIndex Y d).symm j)
      unfold formula at hh
      simp only [Function.comp_apply,Equiv.apply_symm_apply] at hh
      exact hh
    have e : Sum.elim (id (z ∘ (a ∘ Sum.inl))) (z ∘ (a ∘ Sum.inr)) = z ∘ a :=
      funext fun j => by cases j <;> rfl
    have ht := v.sound _ _ (fun i => by rw [e]; exact (move _ _ _).mp (hc (.inl i)))
    rw [e] at ht
    rw [←ht]
    funext j
    obtain ⟨_,h⟩ := hc (.inr j)
    change z (a (v.read j)) ≠ !b j at h
    simpa using h
  · intro hx
    obtain ⟨u,hu⟩ := v.existsRun x
    let z := Function.extend a (Sum.elim x u) (fun _ => false)
    have ez : z ∘ a = Sum.elim x u := funext (fun i => a.injective.extend_apply (Sum.elim x u) (fun _ => false) i)
    refine ⟨z,?_,funext fun i => congrFun ez (.inl i)⟩
    intro i
    change Holds (formula v a b i) z
    simp only [formula,Function.comp_apply]
    cases clauseIndex Y d i with
    | inl j => exact (move _ _ _).mpr (by rw [ez]; exact hu j)
    | inr j =>
      refine ⟨0,?_⟩
      change (z ∘ a) (v.read j) ≠ !b j
      rw [ez,←hx,←v.sound x u hu]
      simp

#print axioms matches_formula
end
end Astra.Build
