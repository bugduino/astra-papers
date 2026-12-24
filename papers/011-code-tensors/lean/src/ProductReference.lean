import RefCode
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Nat.Factorization.Induction
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A B : Type} [Fintype R] [DecidableEq R] [Fintype A] [Fintype B]
  [AddCommGroup A] [AddCommGroup B] {r : ℕ}

namespace LinearHalf

def combine (M : LinearHalf R A r) (N : LinearHalf R B r) : LinearHalf R (A × B) r where
  size := M.size
  words := univ.filter (fun x => (fun i => (x i).1) ∈ M.words ∧ (fun i => (x i).2) ∈ N.words)
  zero := mem_filter.mpr ⟨mem_univ _,M.zero,N.zero⟩
  sub := by
    intro x y hx hy
    obtain ⟨_,hx,hy'⟩ := mem_filter.mp hx
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,M.sub hx ha,N.sub hy' hb⟩
  half := by
    intro S hs
    constructor
    · intro x y e
      obtain ⟨_,x₁,x₂⟩ := mem_filter.mp x.property
      obtain ⟨_,y₁,y₂⟩ := mem_filter.mp y.property
      have h := @(M.half S hs).1 ⟨_,x₁⟩ ⟨_,y₁⟩
        (funext fun i => congrArg Prod.fst (congrFun e i))
      have g := @(N.half S hs).1 ⟨_,x₂⟩ ⟨_,y₂⟩
        (funext fun i => congrArg Prod.snd (congrFun e i))
      exact Subtype.ext (funext fun i => Prod.ext
        (congrFun (congrArg Subtype.val h) i) (congrFun (congrArg Subtype.val g) i))
    · intro a
      obtain ⟨x,hx⟩ := (M.half S hs).2 (fun i => (a i).1)
      obtain ⟨y,hy⟩ := (N.half S hs).2 (fun i => (a i).2)
      exact ⟨⟨fun i => (x.val i,y.val i),mem_filter.mpr
        ⟨mem_univ _,x.property,y.property⟩⟩,funext fun i => Prod.ext (congrFun hx i) (congrFun hy i)⟩

def reletter (M : LinearHalf R A r) (e : B ≃+ A) : LinearHalf R B r where
  size := M.size
  words := univ.filter (fun x => (e ∘ x) ∈ M.words)
  zero := mem_filter.mpr ⟨mem_univ _,by simpa [Function.comp_def] using M.zero⟩
  sub := by
    intro x y hx hy
    have H := M.sub (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa [Function.comp_def,Pi.sub_def] using H⟩
  half := by
    intro S hs
    constructor
    · intro x y he
      have h := @(M.half S hs).1 ⟨_,(mem_filter.mp x.property).2⟩ ⟨_,(mem_filter.mp y.property).2⟩
        (funext fun i => congrArg e (congrFun he i))
      exact Subtype.ext (funext fun i => e.injective (congrFun (congrArg Subtype.val h) i))
    · intro a
      obtain ⟨w,hw⟩ := (M.half S hs).2 (e ∘ a)
      refine ⟨⟨e.symm ∘ w.val,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
      · simp [Function.comp_def,w.property]
      · funext i
        exact (congrArg e.symm (congrFun hw i)).trans (e.symm_apply_apply _)
end LinearHalf
end Candidate
