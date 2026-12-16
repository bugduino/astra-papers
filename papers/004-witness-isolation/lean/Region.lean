import SolverCost
import Tags
namespace Iso
open Finset
noncomputable section

variable {I J : Type} {l r : ℕ}

def fstPart (z : V (I ⊕ J)) : V I := fun i => z (.inl i)
def sndPart (z : V (I ⊕ J)) : V J := fun i => z (.inr i)
def pack (v : V I) (w : V J) : V (I ⊕ J) := Sum.elim v w

@[simp] theorem fst_pack (v : V I) (w : V J) : fstPart (pack v w) = v := rfl
@[simp] theorem snd_pack (v : V I) (w : V J) : sndPart (pack v w) = w := rfl
@[simp] theorem pack_parts (z : V (I ⊕ J)) : pack (fstPart z) (sndPart z) = z := by
  funext i; cases i <;> rfl

theorem tri_pack (v u t : V I) (w : V J) :
    tri (pack v w) (pack u w) (pack t w) = pack (tri v u t) w := by
  funext i
  cases i with
  | inl i => rfl
  | inr j => simp [tri,pack]

def restricted (a : Fin l → Row I) (w : V J) (z : V (I ⊕ J)) : Prop :=
  accepts a (fstPart z) ∧ sndPart z = w

theorem restricted_flat (a : Fin l → Row I) (w : V J) :
    Flat (restricted a w) := by
  intro x y z hx hy hz
  refine ⟨system_flat a hx.1 hy.1 hz.1,?_⟩
  change tri (sndPart x) (sndPart y) (sndPart z) = _
  rw [hx.2,hy.2,hz.2]
  funext i; simp [tri]

def liftRow (J : Type) (a : Row I) : Row (I ⊕ J) :=
  ⟨fun z => a.val (fstPart z),fun _ _ _ => a.property _ _ _⟩

def pinRow (I : Type) (w : V J) (j : J) : Row (I ⊕ J) :=
  ⟨_,aff_xor (aff_var (.inr j)) (aff_const (w j))⟩

def region [Fintype J] (a : Fin l → Row I) (w : V J) :
    Fin (l+Fintype.card J) → Row (I ⊕ J) :=
  Fin.append (fun i => liftRow J (a i)) (fun k => pinRow I w ((Fintype.equivFin J).symm k))

theorem region_iff [Fintype J] (a : Fin l → Row I) (w : V J) (z : V (I ⊕ J)) :
    accepts (region a w) z ↔ restricted a w z := by
  rw [region,accepts_append]
  apply and_congr_right
  intro _
  have hx (x y : Bool) : (x ^^ y) = false ↔ x = y := by decide +revert
  constructor
  · intro h
    funext j
    have hh := h (Fintype.equivFin J j)
    simp only [Equiv.symm_apply_apply] at hh
    exact (hx _ _).mp hh
  · intro h k
    exact (hx _ _).mpr (congrFun h _)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def fiber (M : Ret (I ⊕ J)) (w : V J) : Finset (V I) := by
  classical
  exact univ.filter (fun v => M.holds (pack v w))

omit [Fintype J] [DecidableEq J] in
@[simp] theorem fiber_iff (M : Ret (I ⊕ J)) (w : V J) (v : V I) :
    v ∈ fiber M w ↔ M.holds (pack v w) := by
  classical
  simp [fiber]

omit [Fintype J] [DecidableEq J] in
theorem fiber_flat (M : Ret (I ⊕ J)) (w : V J) : Flat (· ∈ fiber M w) := by
  intro x y z hx hy hz
  simp only [fiber_iff] at *
  rw [← tri_pack]
  exact M.holds_flat hx hy hz

theorem singleton_iff {A : Type} (s : Finset A) :
    s.card = 1 ↔ ∃! a, a ∈ s := by
  classical
  rw [card_eq_one]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,mem_singleton_self _,fun _ => mem_singleton.mp⟩
  · rintro ⟨a,ha,hu⟩
    exact ⟨a, by ext y; rw [mem_singleton]; exact ⟨hu y, fun h => h.symm ▸ ha⟩⟩

theorem score_iff (a : Fin l → Row I) (w : V J) (out : Fin r → Row (I ⊕ J)) :
    (slice (fiber (Ret.solve out) w) a).card = 1 ↔
      ∃! z, accepts out z ∧ restricted a w z := by
  rw [singleton_iff]
  have h (z : V (I ⊕ J)) :
      accepts out z ∧ restricted a w z ↔
        fstPart z ∈ slice (fiber (Ret.solve out) w) a ∧ sndPart z = w := by
    simp only [slice,mem_filter,fiber_iff,Ret.solve_holds,restricted]
    by_cases hz : sndPart z = w
    · simp [← hz,accepts]
    · simp [hz]
  simp_rw [h]
  constructor
  · rintro ⟨v,hv,hu⟩
    refine ⟨pack v w,⟨hv,rfl⟩,fun z hz => ?_⟩
    rw [← (hu _ hz.1),← hz.2,pack_parts]
  · rintro ⟨z,hz,hu⟩
    exact ⟨fstPart z,hz.1,fun v hv => congrArg fstPart (hu (pack v w) ⟨hv,rfl⟩)⟩

end
end Iso
