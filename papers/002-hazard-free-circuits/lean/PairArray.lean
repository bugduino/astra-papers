import PairNumbers

/-! Tables in the machine are lists of actual entries. Reading one
walks the corresponding prefix. Tabulation takes a uniform producer,
not a family of pointers supplied by the semantics. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {n : I → ℕ} {f : ∀ i, Fin (n i) → Cell}

def array {n : ℕ} (f : Fin n → Cell) := line (List.ofFn f)

theorem shift (xs : List Cell) (k : ℕ) :
    Cell.right^[k] (line xs) = line (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [line,Cell.right] using ih []
    | cons x xs => exact ih xs

theorem entry {n : ℕ} (f : Fin n → Cell) (i : Fin n) :
    (Cell.right^[i.val] (array f)).left = f i := by
  rw [array,shift,List.drop_eq_getElem_cons (by simp)]
  simp [line,left]

theorem Runs.atIndex (h : Runs t (fun i => array (f i))) {j : ∀ i, Fin (n i)}
    (k : Count t (fun i => (j i).val)) : Runs t (fun i => f i (j i)) :=
  (h.slide k.read k.bound).fst.cast (fun _ => entry ..)

theorem Runs.buildArray (f : ∀ i, Fin (n i) → Cell) (h : Count t n)
    (body : ∀ {J : Type} {s : Task J} (a : Access s t) (j : ∀ l, Fin (n (a l))),
      Count s (fun l => (j l).val) → Runs s (fun l => f (a l) (j l))) :
    Runs t (fun i => array (f i)) := by
  let v (i : I) (k : ℕ) := line ((List.ofFn (f i)).drop (n i - k))
  have init : Runs t (fun i => v i 0) := Runs.empty.cast fun i => by
    simp [v,List.drop_eq_nil_of_le,line]
  have step {J : Type} {s : Task J} (a : Access s t) (k : J → ℕ)
      (hk : ∀ l, k l < n (a l)) (u : Runs s (fun l => num (k l)))
      (r : Runs s (fun l => v (a l) (k l))) : Runs s (fun l => v (a l) (k l+1)) := by
    let j (l : J) : Fin (n (a l)) := ⟨n (a l) - (k l + 1),by have := hk l; omega⟩
    have H := Count.mk u ((h.bound.pull a).mono (fun l => (hk l).le))
    have z := body a j ((h.pull a).sub H.succ)
    apply (z.both r).cast
    intro l
    have d := hk l
    unfold v
    rw [List.drop_eq_getElem_cons (l:=List.ofFn (f (a l))) (i:=n (a l)-(k l+1))
      (by simp; omega)]
    simp only [line,List.foldr_cons,List.getElem_ofFn]
    rw [show n (a l)-(k l+1)+1 = n (a l)-k l by omega]
  exact (Runs.repeat n v h.read h.bound init step).cast fun i => by simp [v,array]



theorem Runs.range (h : Count t n) :
    Runs t (fun i => series (fun j => num j.val) (List.finRange (n i))) := by
  apply (Runs.buildArray (fun i j => num j.val) h (fun _ _ k => k.read)).cast
  intro i
  simp only [array,series,List.ofFn_eq_map]

theorem Runs.put (h : Runs t (fun i => array (f i))) (len : Count t n)
    (j : ∀ i, Fin (n i)) (k : Count t (fun i => (j i).val)) {v : I → Cell} (y : Runs t v) :
    Runs t (fun i => array (Function.update (f i) (j i) (v i))) := by
  apply Runs.buildArray _ len
  intro J s a l u
  have E := u.eq (k.pull a)
  have old := (h.pull a).atIndex (j:=l) u
  exact (Runs.cond E (y.pull a) old).cast fun i => by
    by_cases eq : l i = j (a i)
    · simp [eq]; rw [eq,Function.update_self]
    · simp [Function.update_of_ne eq,← Fin.ext_iff,eq]

#print axioms Runs.put

end Hazard.Machine
