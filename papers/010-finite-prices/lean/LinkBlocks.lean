import Blocks10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}

lemma eliminate {S : Type} (eq : S ≃ Fin n) (p : S → Prop) :
    (∀ i, p (eq.symm i)) ↔ ∀ j, p j := eq.symm.surjective.forall.symm

namespace Block
def next (v : Block f g n) (u : Block g h m) : Block f h (n+m) := by
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let a := fun i : Fin n => e (.inl i)
  let b := fun i : Fin m => e (.inr i)
  let left : I ⊕ Fin n → I ⊕ Fin (n+m) := Sum.map id a
  let right : J ⊕ Fin m → I ⊕ Fin (n+m) := Sum.elim (left ∘ v.read) (Sum.inr ∘ b)
  let c : Fin n ⊕ Fin m → Clause (I ⊕ Fin (n+m)) :=
    Sum.elim (fun i => rename left (v.clauses i)) (fun j => rename right (u.clauses j))
  have hl (x) (z : BitVec (Fin (n+m))) :
      Sum.elim (f x) z ∘ left = Sum.elim (f x) (z ∘ a) :=
    funext fun i => by cases i <;> rfl
  have hr (x) (z : BitVec (Fin (n+m))) (ok : ∀ i, Holds (v.clauses i) (Sum.elim (f x) (z ∘ a))) :
      Sum.elim (f x) z ∘ right = Sum.elim (g x) (z ∘ b) := by
    funext i
    cases i with
    | inl i =>
      change (Sum.elim (f x) z ∘ left) (v.read i) = g x i
      rw [hl]; exact congrFun (v.sound x _ ok) i
    | inr i => rfl
  refine ⟨v.steps+u.steps+1,c ∘ e.symm,right ∘ u.read,?_,?_⟩
  · intro x
    obtain ⟨s,hs⟩ := v.existsRun x
    obtain ⟨t,ht⟩ := u.existsRun x
    let z := Sum.elim s t ∘ e.symm
    have za : z ∘ a = s := by funext i; simp [z,a]
    have zb : z ∘ b = t := by funext i; simp [z,b]
    refine ⟨z,(eliminate e (fun j => Holds (c j) (Sum.elim (f x) z))).mpr ?_⟩
    rintro (i|i)
    · exact (move left _ (v.clauses i)).mpr (by rw [hl,za]; exact hs i)
    · exact (move right _ (u.clauses i)).mpr (by rw [hr x z (by rw [za]; exact hs),zb]; exact ht i)
  · intro x z hh
    have he := (eliminate e (fun j => Holds (c j) (Sum.elim (f x) z))).mp hh
    have hs (i) : Holds (v.clauses i) (Sum.elim (f x) (z ∘ a)) := by
      rw [←hl]; exact (move _ _ _).mp (he (.inl i))
    rw [←Function.comp_assoc,hr x z hs]
    exact u.sound x _ (fun i => by rw [←hr x z hs]; exact (move _ _ _).mp (he (.inr i)))

def join (v : Block f g n) (u : Block f h m) : Block f (fun x => Sum.elim (g x) (h x)) (n+m) :=
  let w := (u.inputs (fun x => Sum.elim (f x) (g x)) Sum.inl (fun _ => rfl)).keep
  ((v.keep.next w).post (Sum.map Sum.inr id)).same (fun _ => rfl)
    (fun x => funext (fun j => by cases j <;> rfl))

def batch [Fintype L] (e : L ≃ Fin (Fintype.card L)) {v : L → X → BitVec J}
    (bs : ∀ l, Block f (v l) n) :
    Block f (fun x (p : L × J) => v p.1 x p.2) (Fintype.card L*n) := by
  let a : L × Fin n ≃ Fin (Fintype.card L*n) :=
    (Equiv.prodCongr e (Equiv.refl _)).trans finProdFinEquiv
  let link (l) : I ⊕ Fin n → I ⊕ Fin (Fintype.card L*n) := Sum.map id (fun i => a (l,i))
  let c (j : L × Fin n) := rename (link j.1) ((bs j.1).clauses j.2)
  have he (x) (z : BitVec (Fin (Fintype.card L*n))) (l) :
      Sum.elim (f x) z ∘ link l = Sum.elim (f x) (fun i => z (a (l,i))) :=
    funext fun i => by cases i <;> rfl
  refine ⟨(univ.sup (fun i => (bs i).steps)) + 1,c ∘ a.symm,fun j => link j.1 ((bs j.1).read j.2),?_,?_⟩
  · intro x
    choose z hz using fun l => (bs l).existsRun x
    let t := Function.uncurry z ∘ a.symm
    refine ⟨t,(eliminate a (fun j => Holds (c j) (Sum.elim (f x) t))).mpr ?_⟩
    rintro ⟨l,i⟩
    refine (move (link l) _ _).mpr ?_
    rw [he]; simpa [t] using hz l i
  · intro x z hh
    have ok := (eliminate a (fun j => Holds (c j) (Sum.elim (f x) z))).mp hh
    funext j
    have hc (i) : Holds ((bs j.1).clauses i) (Sum.elim (f x) (fun i => z (a (j.1,i)))) := by
      rw [←he x z j.1]; exact (move _ _ _).mp (ok (j.1,i))
    change (Sum.elim (f x) z ∘ link j.1) ((bs j.1).read j.2) = _
    rw [he]; exact congrFun ((bs j.1).sound x _ hc) j.2

#print axioms next
#print axioms batch
end Block
end
end Astra.Build
