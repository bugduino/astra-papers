import Occupancy
import Raw

/-!
Directed compilation using only finite names, Boolean signs and gate
indices. No guessed satisfying assignment or witness tables are inputs.
-/
namespace Study003.Stream
open Gates Compiler Emit
open Link (Atom)
variable {V : Type} {n m k l : ℕ}

def make (w : Fin n → V) : (g : Op n) → (Local g → V) → List (Row V)
  | .const a, f => [.one ⟨f (),a⟩]
  | .neg i, f => [.two (pos (w i)) (pos (f ()))]
  | .conj i j, f =>
    let f : Fin 6 → V := f
    [.three (pos (f 1)) (pos (f 2)) (pos (f 5)),
     .three (neg (f 5)) (pos (f 3)) (pos (f 4)),
     .two (neg (f 0)) (pos (f 4)),
     .three (neg (w i)) (pos (f 3)) (pos (f 4)),
     .three (neg (w j)) (pos (f 2)) (pos (f 4))]

theorem erase_gate (w : Fin n → V) (g : Op n) (f : Local g → V) :
    (gate w g f).map erase = make w g f := by cases g <;> rfl

def run : {n m : ℕ} → (p : Circuit n m) → (Fin n → V) → (Extra p → V) → List (Row V)
  | _,_,.done,_,_ => []
  | _,_,.step g p,w,f =>
    make w g (fun j => f (.inl j)) ++
      run p (cons (f (.inl (out g))) w) (fun j => f (.inr j))

theorem erase_rows (p : Circuit n m) (w : Fin n → V) (f : Extra p → V) :
    (rows p w f).map erase = run p w f := by
  induction p with
  | done => rfl
  | step g c ih => rw [run,rows,List.map_append,erase_gate,ih]

def branch (p : Circuit n m) (i : Fin m) (a : Atom V) (w : Side p → V) : List (Row V) :=
  let u := fun j => w (.inl j)
  let f := fun j => w (.inr (.inl j))
  let t := fun j => w (.inr (.inr j))
  run p u f ++ [.three a (neg (wires p u f i)) (pos (t none))] ++
    (List.finRange n).map (fun j => .three a.neg (pos (u j)) (pos (t (some j))))

theorem erase_side (p : Circuit n m) (i : Fin m) (a : Atom V) (w : Side p → V) :
    (side p i a w).map erase = branch p i a w := by
  simp only [side,branch,List.map_append,List.map_map,erase_rows]
  rfl

variable (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l)

def inputRows : List (Row (Vars p q)) :=
  branch p i (neg none) (left p q) ++ branch q j (pos none) (Compiler.right p q)

theorem erase_system : (system p q i j).map erase = inputRows p q i j := by
  rw [system,List.map_append,erase_side,erase_side,inputRows]

def localDec (g : Op n) : DecidableEq (Local g) := by
  cases g <;> unfold Local <;> infer_instance

def extraDec : {n m : ℕ} → (p : Circuit n m) → DecidableEq (Extra p)
  | _,_,.done => inferInstanceAs (DecidableEq Empty)
  | _,_,.step g r => by
    letI := extraDec r
    letI := localDec g
    exact inferInstanceAs (DecidableEq (Local g ⊕ Extra r))

def sideDec (p : Circuit n m) : DecidableEq (Side p) := by
  letI : DecidableEq (Extra p) := extraDec p
  unfold Side
  infer_instance

def namesDec : DecidableEq (Vars p q) := by
  letI : DecidableEq (Side p) := sideDec p
  letI : DecidableEq (Side q) := sideDec q
  unfold Vars
  infer_instance

def symbols : Row V → List V
  | .one x => [x.var]
  | .two x y => [x.var,y.var]
  | .three x y z => [x.var,y.var,z.var]

theorem erase_symbols (bs : List (Link.Block V)) :
    (bs.map erase).flatMap symbols = bs.flatMap vars := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons]
    obtain ⟨_,_,r⟩ := b
    cases r <;> rfl

#print axioms erase_system

def slice (d : V → ℕ) (i : V) : List (Edge d) :=
  (List.finRange (d i)).map (fun u => ⟨i,u⟩)

def edges (d : V → ℕ) (names : List V) := names.flatMap (slice d)

theorem slice_mem (d : V → ℕ) (i : V) (x : Edge d) : x ∈ slice d i ↔ x.1 = i := by
  obtain ⟨j,u⟩ := x
  constructor
  · intro h
    obtain ⟨_,_,e⟩ := List.mem_map.mp h
    exact (congrArg Sigma.fst e).symm
  · intro e
    change j = i at e
    subst i
    exact List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩

theorem edges_perm [Fintype V] (d : V → ℕ) (names : List V)
    (hn : names.Nodup) (hc : ∀ i, i ∈ names) :
    (edges d names).Perm (Finset.univ : Finset (Edge d)).toList := by
  have he : (edges d names).Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro i _
      apply (List.nodup_finRange _).map
      intro a b h
      simpa using h
    · refine List.Pairwise.imp ?_ hn
      intro i j h
      apply List.disjoint_left.mpr
      intro x a b
      exact h (((slice_mem d i x).mp a).symm.trans ((slice_mem d j x).mp b))
  apply (List.perm_ext_iff_of_nodup he Finset.univ.nodup_toList).mpr
  intro x
  exact iff_of_true (List.mem_flatMap.mpr ⟨x.1,hc _,(slice_mem ..).mpr rfl⟩) (by simp)

variable [DecidableEq V]

def next (c : V → ℕ) (i j : V) := c j + (if i = j then 1 else 0)

def update : (V → ℕ) → List V → V → ℕ
  | c, [] => c
  | c, i::is => update (next c i) is

theorem next_eq : next (V:=V) = bump := by
  funext c i j
  by_cases e : i = j <;> simp [next,bump,e]

theorem update_eq (c : V → ℕ) (xs : List V) : update c xs = advance c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons i is ih => rw [update,advance,next_eq,ih]

def tag (d c : V → ℕ) : Row V → Row (Tag d)
  | .one x => .one (mark d c x)
  | .two x y => .two (mark d c x) (mark d (next c x.var) y)
  | .three x y z => .three (mark d c x) (mark d (next c x.var) y)
      (mark d (next (next c x.var) y.var) z)

def number (d : V → ℕ) : (V → ℕ) → List (Row V) → List (Row (Tag d))
  | _, [] => []
  | c, b::bs => tag d c b :: number d (update c (symbols b)) bs

theorem erase_number (d c : V → ℕ) (bs : List (Link.Block V)) :
    (tagAll d c bs).map erase = number d c (bs.map erase) := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [tagAll,List.map_cons,List.map_cons,number,ih,update_eq]
    obtain ⟨_,_,r⟩ := b
    cases r <;> simp [erase,tagRow,tag,vars,symbols,next_eq]

def repeatCount (rs : List (Row V)) (v : V) := (rs.flatMap symbols).count v - 1

def chain {d : V → ℕ} (e : Edge d) : Row (Tag d) := .two (pos (src e)) (neg (dst e))

def normalizeRows (rs : List (Row V)) : List (Row (Tag (repeatCount rs))) :=
  number (repeatCount rs) (fun _ => 0) rs ++
    (edges (repeatCount rs) (rs.flatMap symbols).dedup).map chain

def lastCopy (rs : List (Row V)) (s : V) : Tag (repeatCount rs) :=
  ⟨s,Fin.last _⟩

theorem count_eq [Fintype V] (bs : List (Link.Block V))
    (hf : ∀ i, i ∈ bs.flatMap vars) :
    repeatCount (bs.map erase) = copies bs := by
  funext v
  rw [repeatCount,erase_symbols,copies,no_padding_of_full bs hf]
  have change_dec (A B : DecidableEq V) (xs : List V) :
      @List.count V (@instBEqOfDecidableEq V A) v xs =
      @List.count V (@instBEqOfDecidableEq V B) v xs := by
    obtain rfl : A = B := Subsingleton.elim _ _
    rfl
  exact congrArg (· - 1) (change_dec _ _ _)

#print axioms count_eq

end Study003.Stream
