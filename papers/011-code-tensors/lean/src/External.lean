import TileSolve
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type} [Fintype I] [DecidableEq I]
  (L : T → I → V) (f : T → X → I → A) (g : V → Y → I → A) (D : Finset I)

def Legal := {z : (T → X) × (V → Y) //
  ∀ t i, f t (z.1 t) i = g (L t i) (z.2 (L t i)) i}

def Outside := {p : V × I // Boundary L p.1 p.2}

def Inputs := {p : Outside L // p.val.2 ∈ Dᶜ}

def outputs (z : Legal L f g) (p : Outside L) := g p.val.1 (z.val.2 p.val.1) p.val.2

def inputs (z : Legal L f g) (p : Inputs L D) := outputs L f g z p.val

def UniqueInputs : Prop :=
  ∀ e, ∃! z : (T → X) × (V → Y), Wired L f g D e z.1 z.2

variable [Zero A]
def extendInput (a : Inputs L D → A) (v : V) (i : I) :=
  if h : Boundary L v i then
    if hi : i ∈ Dᶜ then a ⟨⟨(v,i),h⟩,hi⟩ else 0
  else 0

theorem wired_iff (z : Legal L f g) (a : Inputs L D → A) :
    Wired L f g D (extendInput L D a) z.val.1 z.val.2 ↔ inputs L f g D z = a := by
  constructor
  · intro h
    funext p
    obtain ⟨⟨⟨v,j⟩,hv⟩,hj⟩ := p
    exact (h.2 v j hj hv).trans (by rw [extendInput,dif_pos hv,dif_pos hj])
  · intro he
    refine ⟨z.property,?_⟩
    intro v j hj hv
    rw [extendInput,dif_pos hv,dif_pos hj]
    exact congrFun he ⟨⟨(v,j),hv⟩,hj⟩

theorem input_bijective (H : UniqueInputs L f g D) :
    Function.Bijective (inputs L f g D) := by
  constructor
  · intro z w he
    have a := (wired_iff L f g D z _).mpr he
    have b := (wired_iff L f g D w _).mpr rfl
    exact Subtype.ext ((H _).unique (y₁ := z.val) (y₂ := w.val) a b)
  · intro a
    obtain ⟨z,hz,_⟩ := H (extendInput L D a)
    exact ⟨⟨z,hz.1⟩,(wired_iff L f g D ⟨z,hz.1⟩ a).mp hz⟩

theorem output_injective (H : UniqueInputs L f g D) :
    Function.Injective (outputs L f g) :=
  fun _ _ h => (input_bijective L f g D H).1 (funext fun p => congrFun h p.val)

end Candidate.Row.Net
