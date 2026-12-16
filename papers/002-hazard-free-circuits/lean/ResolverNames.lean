import ResolverAction

/-! Explicit list representations of the names in the concrete kit.
A set bit selects a whole monomial, with multiplicities intact. -/
namespace Hazard.Build.Resolver
open Fast Recolor Public Naming
variable {b n r : ℕ}

def sourceTerms (h : 2^b ≤ (b+1)^r) (i : Fin n) :=
  (((List.finRange (2^b)).filter (fun j => i.val.testBit j.val)).map
    (fun j => word r (symbols h j))).dedup

theorem terms_eq (h : 2^b ≤ (b+1)^r) (i : Fin n) :
    (sourceTerms h i).toFinset = assign h i := by
  ext
  simp [sourceTerms,assign,digits]

theorem terms_le (h : 2^b ≤ (b+1)^r) (i : Fin n) :
    (sourceTerms h i).length ≤ 2^b := by
  have nd : (sourceTerms h i).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nd,terms_eq,assign]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)

def kitTerms (b : ℕ) (i : Fin n) :=
  sourceTerms (radix_spec (Nat.succ_pos b)).2.1 i

theorem concreteNames (sz : n ≤ 2^(2^b)) (i : Fin n) :
    @Spells (concreteKit sz).D (concreteKit sz).eqD b
      ((concreteKit sz).data.name i) (kitTerms b i) := by
  let h := (radix_spec (Nat.succ_pos b)).2.1
  change Spells b (assign h i) (sourceTerms h i)
  exact ⟨List.nodup_dedup _,terms_eq h i,terms_le h i⟩

theorem concrete_resolve (sz : n ≤ 2^(2^b)) (i : Fin n)
    (old : Choice (concreteKit sz).D (concreteKit sz).K (concreteKit sz).J)
    (owner : Color) (x y : Points (concreteKit sz).D (concreteKit sz).K b)
    (a d : Fast.Report (concreteKit sz).K b) :
    let k := concreteKit sz
    letI := k.field
    letI := k.eqK
    letI := k.eqD
    letI : Evaluator k.K := inferInstanceAs (Evaluator (Alphabet b))
    letI := k.sizeD
    let p := k.data
    let z := action (kitTerms b i) p.maps p.nodes (p.fieldList ×ˢ p.mapList) old owner x y a d
    z.out = (menu p).resolve old i owner x y a d ∧ z.cost ≤ actionTime b := by
  let k := concreteKit sz
  exact @action_spec k.K _ k.J k.D b k.field k.eqK (inferInstanceAs (Evaluator (Alphabet b))) k.sizeD k.eqD k.sizeK k.sizeJ
    k.data k.good i _ (concreteNames sz i) old owner x y a d


end Hazard.Build.Resolver
