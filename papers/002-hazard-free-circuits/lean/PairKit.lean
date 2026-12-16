import PairGreedy

/-! Give explicit names to the types and data of the concrete kit.
The adequacy proof is for this exact data, including all list orders. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}
open Fast

def dim (a : Case) := Naming.radix (a.width+1)
abbrev D (a : Case) := Fin (dim a)
abbrev C (a : Case) := Choice (D a) (K a) (Idx a)
abbrev U (a : Case) := Points (D a) (K a) a.width
abbrev V (a : Case) := Fast.Report (K a) a.width
def key (a : Case) : C a → Cell := prod (vector elem) index
def first (a : Case) : U a → Cell := vector (vector elem)
def second (a : Case) : V a → Cell := vector (optional (vector elem))

theorem low (a : Case) : 2^(a.width+1) ≤ (a.width+1+1)^dim a :=
  (Naming.radix_spec (Nat.succ_pos _)).2.1
theorem room (a : Case) : 2*(a.width+1) ≤ (letters a).length := by
  rw [card]
  have h : 16*(a.width+1)^5 < Fintype.card (K a) :=
    (Elem.dimension (degree a) (by unfold degree;positivity)).1
  have := Nat.le_self_pow (by decide : 5 ≠ 0) (a.width+1)
  omega

def nodes (a : Case) := Naming.points (letters a) (nd a) (room a)
def name (a : Case) (i : Fin a.n) := Naming.assign (low a) i
def bundle (a : Case) : Data (Fin a.n) (K a) (Idx a) (D a) a.width :=
  ⟨name a,(palette a).get,⟨0,by unfold palette Greedy.maps;simp⟩,
    nodes a,letters a,List.finRange _,List.finRange _⟩

theorem good (a : Case) : Adequate (bundle a) := (concreteKit (enough a.n)).good

def choices (a : Case) := indices (bundle a)
def protocol (a : Case) := menu (bundle a)

theorem dim_count : Count compiler dim := by
  refine width_count.succ.radix (liftSmall (Costed.width_exp 2)) ?_
  apply (liftSmall (poly_width 2)).mono
  intro x
  have H := Nat.lt_two_pow_self (n:=x.width+1)
  rw [sq,pow_mul]
  exact Nat.pow_le_pow_left H _

theorem key_check : Checks compiler key :=
  Checks.product (A:=fun a => D a → K a) (B:=Idx) (e:=fun _ => vector elem)
    (d:=fun _ => index) (Checks.vector (A:=K) (e:=fun _ => elem) dataField.equal dim_count)
    (Checks.index palette_count.bound)

theorem all_choices (a : Case) (c : C a) : c ∈ choices a := indices_all (good a) _
theorem few_choices (a : Case) : (choices a).length ≤ 2^(37*(a.width+1)) :=
  index_bound (good a)
theorem small (a : Case) : (protocol a).Small a.width := menu_small (good a)
theorem sound (a : Case) : (protocol a).Sound a.width := menu_sound (good a)

#print axioms good
#print axioms sound

end Hazard.Machine.Ink
