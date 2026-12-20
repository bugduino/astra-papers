import LinkBlocks
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}

abbrev Single (f : X → BitVec I) (a : X → Bool) (n : ℕ) :=
  Block f (fun x (_ : Unit) => a x) n

def rule (a b c : I) (u v w : Bool) : Clause I := fun i =>
  if i.val = 0 then (u,a) else if i.val = 1 then (v,b) else (w,c)

lemma rule_iff (a b c : I) (u v w : Bool) (e : BitVec I) :
    Holds (rule a b c u v w) e ↔ ¬ (e a = u ∧ e b = v ∧ e c = w) := by
  simp [Holds,Fin.exists_fin_succ,rule]; tauto

def constant (f : X → BitVec I) (a : Bool) : Single f (fun _ => a) 1 := by
  let p : I ⊕ Fin 1 := Sum.inr 0
  refine ⟨1,fun _ _ => (!a,p),fun _ => p,fun x => ⟨fun _ => a,fun _ => ⟨0,?_⟩⟩,?_⟩
  · simp [p]
  intro x z hh
  obtain ⟨i,hi⟩ := hh 0
  exact funext fun _ => (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ hi

def binary (f : X → BitVec I) (a b : I) (op : Bool → Bool → Bool) :
    Single f (fun x => op (f x a) (f x b)) 4 := by
  let e : Bool × Bool ≃ Fin 4 := (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv
  let p : I ⊕ Fin 4 := Sum.inr 0
  let c (v : Bool × Bool) := rule (Sum.inl a) (Sum.inl b) p v.1 v.2 (!op v.1 v.2)
  refine ⟨1,c ∘ e.symm,fun _ => p,?_,?_⟩
  · intro x
    let z : Fin 4 → Bool := fun _ => op (f x a) (f x b)
    refine ⟨z,(eliminate e (fun j => Holds (c j) (Sum.elim (f x) z))).mpr ?_⟩
    rintro ⟨u,v⟩
    apply (rule_iff _ _ _ _ _ _ _).mpr
    change ¬(f x a = u ∧ f x b = v ∧ op (f x a) (f x b) = !op u v)
    rintro ⟨rfl,rfl,h⟩; simp at h
  · intro x z hh
    have hc := (eliminate e (fun j => Holds (c j) (Sum.elim (f x) z))).mp hh (f x a,f x b)
    have he := (rule_iff _ _ _ _ _ _ _).mp hc
    exact funext fun _ => (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ (fun h => he ⟨rfl,rfl,h⟩)

def gate {a b : X → Bool} (u : Single f a n) (v : Single f b m) (op : Bool → Bool → Bool) :
    Single f (fun x => op (a x) (b x)) (n+m+4) :=
  (u.join v).next (binary _ (Sum.inl ()) (Sum.inr ()) op)

def triple (f : X → BitVec I) (a b c : I) (op : Bool → Bool → Bool → Bool) :
    Single f (fun x => op (f x a) (f x b) (f x c)) 20 := by
  let read (j : I) : Single f (fun x => f x j) 0 := Block.select (fun _ => j) f
  let u := gate (read a) (gate (read b) (read c) (op true)) (fun x y => x && y)
  let v := gate (read a) (gate (read b) (read c) (op false)) (fun x y => (!x) && y)
  refine (gate u v (fun x y => x || y)).same (fun _ => rfl) ?_
  intro x
  cases h : f x a <;> simp [h]

open Cert
def digits (w : ℕ) (g : X → ℤ) (x : X) (i : Fin w) := digitAt i.val (g x)
abbrev Num (f : X → BitVec I) (w : ℕ) (g : X → ℤ) (n : ℕ) := Block f (digits w g) n

def fixed (f : X → BitVec I) (w : ℕ) (z : ℤ) : Num f w (fun _ => z) w := by
  let bs := fun i : Fin w => constant f (digitAt i.val z)
  have he : Fintype.card (Fin w)*1 ≤ w := by simp
  exact ((Block.batch (Finite.Radix.enum _) bs).post (fun j : Fin w => (j,()))).weaken he

#print axioms triple
end
end Astra.Build
