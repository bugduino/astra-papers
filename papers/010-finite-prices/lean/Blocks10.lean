import OrderPack
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}

abbrev BitVec (I : Type) := I → Bool
abbrev Clause (I : Type) := Fin 3 → Bool × I
def Holds (c : Clause I) (y : BitVec I) := ∃ i, y (c i).2 ≠ (c i).1
def rename (p : I → J) (c : Clause I) : Clause J := fun i => ((c i).1,p (c i).2)
lemma move (p : I → J) (y : BitVec J) (c : Clause I) :
    Holds (rename p c) y ↔ Holds c (y ∘ p) := Iff.rfl

structure Block (f : X → BitVec I) (g : X → BitVec J) (n : ℕ) where
  /-- Maximum structural cost to locate a single literal or output wire.
      Local index maps and coefficient lookups are charged separately. -/
  steps : ℕ
  clauses : Fin n → Clause (I ⊕ Fin n)
  read : J → I ⊕ Fin n
  existsRun : ∀ x, ∃ z, ∀ i, Holds (clauses i) (Sum.elim (f x) z)
  sound : ∀ x z, (∀ i, Holds (clauses i) (Sum.elim (f x) z)) → Sum.elim (f x) z ∘ read = g x

variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
namespace Block

def select (p : J → I) (f : X → BitVec I) :
    Block f (fun x => f x ∘ p) 0 :=
  ⟨1,Fin.elim0,Sum.inl ∘ p,fun _ => ⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun _ _ _ => rfl⟩

def same (v : Block f g n) {a : X → BitVec I} {b : X → BitVec J}
    (i : ∀ x, a x = f x) (o : ∀ x, g x = b x) : Block a b n :=
  ⟨v.steps,v.clauses,v.read,fun x => by rw [i]; exact v.existsRun x,by
    intro x z hv
    rw [i] at hv ⊢
    exact (v.sound x z hv).trans (o x)⟩
def post (v : Block f g n) (p : K → J) :
    Block f (fun x => g x ∘ p) n :=
  ⟨v.steps+1,v.clauses,v.read ∘ p,v.existsRun,fun x z hv => congrArg (fun y => y ∘ p) (v.sound x z hv)⟩
def inputs (v : Block f g n) (u : X → BitVec K) (p : I → K) (eq : ∀ x, u x ∘ p = f x) :
    Block u g n := by
  let a := Sum.map p (id : Fin n → Fin n)
  have he (x z) : Sum.elim (u x) z ∘ a = Sum.elim (f x) z := by
    funext j
    cases j with
    | inl i => exact congrFun (eq x) i
    | inr i => rfl
  refine ⟨v.steps+1,fun i => rename a (v.clauses i),a ∘ v.read,?_,?_⟩
  · intro x
    obtain ⟨z,hz⟩ := v.existsRun x
    exact ⟨z,fun i => (move _ _ _).mpr (by rw [he]; exact hz i)⟩
  · intro x z hc
    rw [←Function.comp_assoc,he]
    exact v.sound x z (fun i => by have h := (move _ _ _).mp (hc i); rwa [he] at h)

def keep (v : Block f g n) : Block f (fun x => Sum.elim (f x) (g x)) n := by
  refine ⟨v.steps+1,v.clauses,Sum.elim Sum.inl v.read,v.existsRun,?_⟩
  intro x z hz
  funext j
  cases j with
  | inl i => rfl
  | inr i => exact congrFun (v.sound x z hz) i

def weaken (v : Block f g n) (le : n ≤ m) : Block f g m := by
  let a : I ⊕ Fin n → I ⊕ Fin m := Sum.map id (Fin.castLE le)
  let c (i : Fin m) : Clause (I ⊕ Fin m) :=
    if h : i.val < n then rename a (v.clauses ⟨_,h⟩)
    else fun j => (decide (j.val = 0),Sum.inr i)
  have he (x) (z : BitVec (Fin m)) (i : Fin n) :
      Holds (c (Fin.castLE le i)) (Sum.elim (f x) z) ↔
      Holds (v.clauses i) (Sum.elim (f x) (z ∘ Fin.castLE le)) := by
    have hh : Sum.elim (f x) z ∘ a = Sum.elim (f x) (z ∘ Fin.castLE le) :=
      funext fun j => by cases j <;> rfl
    simp only [c,show (Fin.castLE le i).val = i.val by rfl,dif_pos i.isLt,move,hh]
  refine ⟨v.steps+1,c,a ∘ v.read,?_,?_⟩
  · intro x
    obtain ⟨u,hu⟩ := v.existsRun x
    let z := fun i : Fin m => if h : i.val < n then u ⟨_,h⟩ else false
    have hz : z ∘ Fin.castLE le = u := by funext i; simp [z]
    refine ⟨z,fun i => ?_⟩
    by_cases h : i.val < n
    · exact (he x z ⟨i.val,h⟩).mpr (by rw [hz]; exact hu _)
    · refine ⟨0,?_⟩; simp [c,h,z]
  · intro x z hf
    have hh := v.sound x _ fun i => (he x z i).mp (hf _)
    refine Eq.trans ?_ hh
    funext i; simp only [Function.comp_apply]
    cases v.read i <;> rfl

end Block
end
end Astra.Build
