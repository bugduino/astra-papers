import LeafOpposite
import Triangular
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type} [Fintype I] [DecidableEq I]
  (w : T → I → A) (L : T → I → V)
  (f : T → X → I → A) (g : V → Y → I → A)
  (D : Finset I) (o : I ↪ ℕ)

/-- Entries with no tile on the given digit are boundary ports. -/
def Boundary (v : V) (i : I) := ¬ ∃ t, L t i = v

def matchAt (e : V → I → A) (x : T → X) (v : V) (j : I) :=
  if h : ∃ t, L t j = v then f h.choose (x h.choose) j else e v j

omit [Fintype I] [DecidableEq I] in
theorem from_tile (hl : ∀ i, Function.Injective (fun t => L t i))
    (e : V → I → A) (x : T → X) (t : T) (j : I) :
    matchAt L f e x (L t j) j = f t (x t) j := by
  have E : ∃ s, L s j = L t j := ⟨t,rfl⟩
  rw [matchAt,dif_pos E,show E.choose = t from hl j E.choose_spec]

def Wired (e : V → I → A) (x : T → X) (y : V → Y) : Prop :=
  (∀ t i, f t (x t) i = g (L t i) (y (L t i)) i) ∧
  ∀ v, ∀ j ∈ Dᶜ, Boundary L v j → g v (y v) j = e v j

variable (b : ∀ t, Function.Bijective (fun x => readRows D (f t x)))
  (c : ∀ v, Dual.Backward (g v) D o) (e : V → I → A)

def fill (x : T → X) (v : V) : Y :=
  (Equiv.ofBijective _ (c v).1).symm (readRows Dᶜ (matchAt L f e x v))

def update (x : T → X) (t : T) : X :=
  (Equiv.ofBijective _ (b t)).symm (fun i : D =>
    g (L t i.val) (fill L f g D o c e x (L t i.val)) i.val)

theorem check_free (x : T → X) (v : V) (j : I) (hj : j ∈ Dᶜ) :
    g v (fill L f g D o c e x v) j = matchAt L f e x v j :=
  congrFun ((Equiv.ofBijective _ (c v).1).apply_symm_apply
    (readRows Dᶜ (matchAt L f e x v))) ⟨j,hj⟩

theorem tile_free (x : T → X) (t : T) (i : I) (hi : i ∈ D) :
    f t (update L f g D o b c e x t) i = g (L t i) (fill L f g D o c e x (L t i)) i :=
  congrFun ((Equiv.ofBijective _ (b t)).apply_symm_apply
    (fun j : D => g (L t j.val) (fill L f g D o c e x (L t j.val)) j.val)) ⟨i,hi⟩

theorem triangular (r : T → ℕ)
    (step : ∀ t i s j, L s j = L t i → o i < o j → r s < r t) :
    Earlier r (update L f g D o b c e) := by
  intro t x y h
  apply (b t).1
  funext i
  simp only [readRows,tile_free L f g D o b c e _ t _ i.property]
  apply (c _).2 _ i.property
  intro j hj he
  rw [check_free L f g D o c e _ _ _ hj,check_free L f g D o c e _ _ _ hj]
  unfold matchAt
  split
  · rename_i H
    rw [h H.choose (step t i.val _ j H.choose_spec he)]
  · rfl
end Candidate.Row.Net
