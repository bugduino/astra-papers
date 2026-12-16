import Representation
import Execute

/-!
A uniform binary verifier. For d vertices, exactly the first d² bits
are a permutation matrix. All remaining bits in the fixed witness budget
are forced to zero. The executable checker uses explicit row-major
indexing, finite ranges and Boolean operations.
-/
namespace Study003.MatrixTest
open Orders Gates

variable {n l : ℕ}

abbrev Place (n : ℕ) := Fin n × Fin n
abbrev Bits (n : ℕ) := Place n → Bool

def cells (n : ℕ) : List (Place n) := List.finRange n ×ˢ List.finRange n

@[simp] theorem cells_mem (a : Place n) : a ∈ cells n := by
  obtain ⟨i,j⟩ := a
  simp [cells,List.mem_product]

theorem cells_len (n : ℕ) : (cells n).length = n*n := by
  simp [cells,List.length_product]

def validPair (R : Fin n → Fin n → Bool) (a b : Place n) : Bool :=
  ((a.1 == b.1) == (a.2 == b.2)) &&
  (!(R a.1 b.1) || decide (a.2 < b.2))

def check (R : Fin n → Fin n → Bool) (x : Bits n) : Bool :=
  ((List.finRange n).all fun i => (List.finRange n).any fun j => x (i,j)) &&
  ((cells n).all fun a => (cells n).all fun b =>
    !(x a && x b) || validPair R a b)

theorem check_iff (R : Fin n → Fin n → Bool) (x : Bits n) :
    check R x = true ↔ (∀ a, ∃ i, x (a,i) = true) ∧
      ∀ a b, x a = true → x b = true →
        (a.1 = b.1 ↔ a.2 = b.2) ∧ (R a.1 b.1 = true → a.2 < b.2) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,
    cells_mem,forall_true_left,true_and]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  cases h : x a <;> cases g : x b <;> simp [validPair]
  cases h : R a.1 b.1 <;> by_cases u : a.1 = b.1 <;> by_cases v : a.2 = b.2 <;> simp [u,v]

def encode (R : Fin n → Fin n → Bool)
    (e : Ext (fun i j => R i j = true) n) (a : Place n) : Bool :=
  decide (e.val a.1 = a.2)

theorem encode_check (R : Fin n → Fin n → Bool) (e : Ext (fun i j => R i j = true) n) :
    check R (encode R e) = true := by
  apply (check_iff _ _).mpr
  refine ⟨fun a => ⟨e.val a,by simp [encode]⟩,?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ ha hb
  simp [encode] at ha hb
  subst i
  subst j
  exact ⟨e.val.injective.eq_iff.symm, e.property a b⟩

theorem check_count (R : Fin n → Fin n → Bool) :
    Fintype.card {x : Bits n // check R x = true} =
    Fintype.card (Ext (fun i j => R i j = true) n) := by
  symm
  apply Fintype.card_congr
  apply Equiv.ofBijective (fun e => ⟨encode R e,encode_check R e⟩)
  constructor
  · intro e f h
    apply Subtype.ext
    apply Equiv.ext
    intro a
    have e' : encode R e (a,f.val a) = encode R f (a,f.val a) :=
      congrFun (congrArg Subtype.val h) _
    simpa [encode] using e'
  · rintro ⟨x,hx⟩
    obtain ⟨ha,hb⟩ := (check_iff _ _).mp hx
    choose f hf using ha
    have law (a b : Fin n) := hb (a,f a) (b,f b) (hf a) (hf b)
    have inj : Function.Injective f := fun a b h => (law a b).1.mpr h
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
    let w : Ext (fun i j => R i j = true) n := ⟨e,fun a b => (law a b).2⟩
    refine ⟨w,Subtype.ext ?_⟩
    funext a
    obtain ⟨a,i⟩ := a
    change decide (f a = i) = x (a,i)
    by_cases h : f a = i
    · subst i
      simp [hf]
    · have h' : x (a,i) ≠ true :=
        fun hx => h ((hb (a,f a) (a,i) (hf a) hx).1.mp rfl)
      simp [h, Bool.eq_false_iff.mpr h']

/-- Only indices inside the actual witness are queried. -/
def take (n : ℕ) (w : Env l) (a : Place n) : Bool :=
  let i := a.2.val + n*a.1.val
  if h : i < l then w ⟨i,h⟩ else false

def clean (n : ℕ) (w : Env l) :=
  (List.finRange l).all fun i => decide (i.val < n*n) || !(w i)

def accept (R : Fin n → Fin n → Bool) (w : Env l) :=
  clean n w && check R (take n w)

theorem clean_iff (w : Env l) : clean n w = true ↔ ∀ i : Fin l, n*n ≤ i.val → w i = false := by
  simp [clean,or_iff_not_imp_left]

def extend (l : ℕ) (x : Bits n) (i : Fin l) :=
  if h : i.val < n*n then x (finProdFinEquiv.symm ⟨i.val,h⟩) else false

theorem clean_extend (x : Bits n) : clean n (extend l x) = true := by
  apply (clean_iff _).mpr
  intro i hi
  simp [extend,not_lt.mpr hi]

theorem take_eq (h : n*n ≤ l) (w : Env l) (a : Place n) :
    take n w a = w ((finProdFinEquiv a).castLE h) := by
  have hi := Nat.lt_of_lt_of_le (finProdFinEquiv a).isLt h
  change (if h : (finProdFinEquiv a).val < l then w ⟨_,h⟩ else false) = _
  rw [dif_pos hi]
  rfl

theorem take_extend (h : n*n ≤ l) (x : Bits n) : take n (extend l x) = x := by
  funext a
  rw [take_eq h]
  unfold extend
  split
  · exact congrArg x (Equiv.symm_apply_apply finProdFinEquiv a)
  · rename_i hnot
    exact False.elim (hnot (finProdFinEquiv a).isLt)

theorem extend_take (h : n*n ≤ l) (w : Env l) (hw : clean n w = true) :
    extend l (take n w) = w := by
  funext i
  unfold extend
  split
  · rw [take_eq h,Equiv.apply_symm_apply]
    rfl
  · exact ((clean_iff w).mp hw i (by omega)).symm

theorem count (R : Fin n → Fin n → Bool) (h : n*n ≤ l) :
    Fintype.card {w : Env l // accept R w = true} =
    Fintype.card (Ext (fun i j => R i j = true) n) := by
  rw [← check_count]
  apply Fintype.card_congr
  refine ⟨fun w => ⟨take n w.val,(Bool.and_eq_true _ _ |>.mp w.property).2⟩,
    fun x => ⟨extend l x.val,?_⟩,?_,?_⟩
  · simp [accept,clean_extend,take_extend h,x.property]
  · intro w
    exact Subtype.ext (extend_take h w.val (Bool.and_eq_true _ _ |>.mp w.property).1)
  · intro x
    exact Subtype.ext (take_extend h _)

#print axioms accept
#print axioms count
end Study003.MatrixTest
