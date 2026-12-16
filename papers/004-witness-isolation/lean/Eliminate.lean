import Dots

/-! Adding one binary affine equation to a retraction. The state is a
consistency bit and an affine map. When consistent, the map takes every
point to a solution and fixes every solution. -/
namespace Iso
noncomputable section
open Finset
structure Ret (I : Type) where
  ok : Bool
  col : I → Row I

namespace Ret
variable {I : Type}

def act (M : Ret I) (x : V I) : V I := fun i => (M.col i).val x

def Spec (M : Ret I) (P : V I → Prop) : Prop :=
  (M.ok = true → ∀ x, P (M.act x)) ∧ ∀ x, P x → M.ok = true ∧ M.act x = x

def initial (I : Type) : Ret I := ⟨true,fun i => ⟨_,aff_var i⟩⟩
theorem init_spec (I : Type) : (initial I).Spec (fun _ => True) :=
  ⟨fun _ _ => trivial,fun _ _ => ⟨rfl,rfl⟩⟩

theorem affine (M : Ret I) (x y z : V I) :
    M.act (tri x y z) = tri (M.act x) (M.act y) (M.act z) :=
  funext fun i => (M.col i).property x y z

def test (M : Ret I) (r : Row I) : Row I :=
  ⟨fun x => r.val (M.act x), by
    intro x y z; dsimp; rw [M.affine, r.property]⟩

variable [DecidableEq I]

def scan (g : Row I) : List I → V I
  | [] => origin I
  | i::l => if g.val (basis i) ^^ g.val (origin I) then basis i else scan g l

theorem scan_spec (g : Row I) (l : List I)
    (h : g.val (scan g l) = g.val (origin I)) :
    ∀ i ∈ l, g.val (basis i) = g.val (origin I) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [scan] at h
    by_cases he : g.val (basis i) = g.val (origin I)
    · simp [he] at h
      exact List.forall_mem_cons.mpr ⟨he,ih h⟩
    · have ha : (g.val (basis i) ^^ g.val (origin I)) = true := by
        cases hb : g.val (basis i) <;> cases hc : g.val (origin I) <;> simp_all
      rw [if_pos ha] at h
      contradiction

variable [Fintype I]

def pivot (g : Row I) := scan g univ.toList

theorem pivot_spec (g : Row I) (h : g.val (pivot g) = g.val (origin I)) (x : V I) :
    g.val x = g.val (origin I) :=
  constant_on_basis g (fun i => scan_spec g _ h i (by simp)) x

def fixPoint (M : Ret I) (r : Row I) (x : V I) : V I :=
  if (M.test r).val x then
    tri (M.act x) (M.act (origin I)) (M.act (pivot (M.test r))) else M.act x

theorem aff_fix (M : Ret I) (r : Row I) (i : I) :
    Aff (fun x => M.fixPoint r x i) := by
  let d := M.act (origin I) i ^^ M.act (pivot (M.test r)) i
  have he (x : V I) : M.fixPoint r x i = (M.act x i ^^ ((M.test r).val x && d)) := by
    unfold fixPoint
    cases h : (M.test r).val x <;> simp [tri,d,Bool.xor_assoc]
  simp_rw [he]
  apply aff_xor (M.col i).property
  cases hd : d
  · simp only [Bool.and_false]; apply aff_const
  · simp only [Bool.and_true]; exact (M.test r).property

def step (M : Ret I) (r : Row I) : Ret I :=
  ⟨M.ok && (!((M.test r).val (origin I)) || !((M.test r).val (pivot (M.test r)))),
   fun i => ⟨_, M.aff_fix r i⟩⟩

theorem step_act (M : Ret I) (r : Row I) (x : V I) :
    (M.step r).act x = M.fixPoint r x := rfl
end Ret
end
end Iso
