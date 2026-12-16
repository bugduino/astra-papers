import Direct

/-!
Materialize a state key as two remaining budgets followed by one
palette position per block. A palette may have duplicate entries.
The earliest occurrence gives the same code on every use. The blank
state and each child can be computed without expanding an assignment
tree or comparing functions.
-/
namespace Hazard.Build.Direct.Flat
open Emit Fast Recolor

abbrev Digits := List ℕ
abbrev State (m : ℕ) (C : Type) (k : ℕ) := Key (Fin m) C k
variable {C I U V : Type} {m k : ℕ} [DecidableEq C]

def encode (cs : List C) (x : State m C k) : Digits :=
  (x.2 false).val :: (x.2 true).val :: List.ofFn (fun j => cs.idxOf (x.1 j))

def codeAt (x : Digits) (i : ℕ) := x[i]?.getD 0

def decode (cs : List C) (blank : C) (m k : ℕ) (x : Digits) : State m C k :=
  (fun j => cs[codeAt x (j.val+2)]?.getD blank,
   fun v => ⟨min (codeAt x (if v then 1 else 0)) k,by omega⟩)

def freshKey (pos m k : ℕ) : Digits := k :: k :: List.replicate m pos

def update (x : Digits) (i pos : ℕ) (v : Bool) : Digits :=
  let loc := if v then 1 else 0
  (x.set (i+2) pos).set loc (codeAt x loc - 1)

theorem at_block (cs : List C) (x : State m C k) (j : Fin m) :
    codeAt (encode cs x) (j.val+2) = cs.idxOf (x.1 j) := by
  simp [codeAt,encode,List.getElem?_ofFn,j.isLt]

theorem decode_eq (cs : List C) (blank : C) (full : ∀ c, c ∈ cs) (x : State m C k) :
    decode cs blank m k (encode cs x) = x := by
  apply Prod.ext
  · funext i
    simp only [decode,at_block]
    rw [List.getElem?_idxOf (full _)]
    rfl
  · funext b
    apply Fin.ext
    have := (x.2 b).isLt
    cases b <;> simp [encode,decode,codeAt] <;> omega

theorem injective (cs : List C) (blank : C) (full : ∀ c, c ∈ cs) :
    Function.Injective (encode (m:=m) (k:=k) cs) :=
  Function.LeftInverse.injective (g := decode cs blank m k) (decode_eq cs blank full)

theorem fresh_eq (cs : List C) (p : Plan I C U V) (m k : ℕ) :
    freshKey (cs.idxOf p.start) m k = encode cs (initial p (Fin m) k) := by
  simp [freshKey,encode,initial]

theorem replace (f : Fin m → ℕ) (i : Fin m) (b : ℕ) :
    (List.ofFn f).set i.val b = List.ofFn (Function.update f i b) := by
  apply List.ext_getElem
  · simp
  · intro j _ hj
    rw [List.getElem_set]
    simp only [List.getElem_ofFn]
    by_cases h : i.val = j
    · subst j; simp
    · simp [h,Function.update_of_ne (show (⟨j,by simpa using hj⟩ : Fin m) ≠ i by
        intro e
        exact h (congrArg Fin.val e.symm))]

theorem update_eq (cs : List C) (x : State m C k) (block : I → Fin m)
    (i : I) (new : C) (v : Bool) :
    update (encode cs x) (block i).val (cs.idxOf new) v =
      encode cs (child block x v i new) := by
  have H : Function.update (fun j => cs.idxOf (x.1 j)) (block i) (cs.idxOf new) =
      fun j => cs.idxOf ((Function.update x.1 (block i) new) j) := by
    funext j
    by_cases h : j = block i
    · subst j; simp
    · simp [h]
  cases v <;> simp [update,encode,child,codeAt,decrease,after,remaining,replace,H]

theorem length (cs : List C) (x : State m C k) : (encode cs x).length = m+2 := by
  simp [encode]

theorem digits (cs : List C) (full : ∀ c, c ∈ cs) (x : State m C k) :
    ∀ a ∈ encode cs x, a ≤ k+cs.length := by
  intro a ha
  have h := (x.2 false).isLt
  have l := (x.2 true).isLt
  simp only [encode,List.mem_cons,List.mem_ofFn] at ha
  rcases ha with rfl|rfl|⟨j,rfl⟩
  · omega
  · omega
  · have := List.idxOf_lt_length (full (x.1 j))
    omega

#print axioms decode_eq
#print axioms update_eq
#check List.getElem_idxOf
#check List.getElem?_idxOf
#check List.ofFn_const

end Hazard.Build.Direct.Flat
