import SurfaceMass
import WireAverage
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type}
  (L : T → I → V) (f : T → X → I → A) (g : V → Y → I → A)

/-- Actual boundary values on the unused check ports, supplied values on
each internal edge, and no other independent port choices. -/
def wire (e : Outside L → A) (u : T × I → A) : (T → I → A) × (V → I → A) :=
  (fun t i => u (t,i),fun v i =>
    if h : ∃ t, L t i = v then u (h.choose,i) else e ⟨(v,i),h⟩)

theorem wire_in (hl : ∀ i, Function.Injective (fun t => L t i))
    (e : Outside L → A) (u : T × I → A) (t : T) (i : I) :
    (wire L e u).2 (L t i) i = u (t,i) := by
  have E : ∃ s, L s i = L t i := ⟨t,rfl⟩
  simp only [wire,dif_pos E,show E.choose = t from hl i E.choose_spec]

theorem wire_out (e : Outside L → A) (u : T × I → A) (p : Outside L) :
    (wire L e u).2 p.val.1 p.val.2 = e p := by
  simp only [wire,dif_neg p.property]
  rfl

def taken (z : Legal L f g) (j : T × I) := f j.1 (z.val.1 j.1) j.2

theorem recovers (z : Legal L f g) :
    wire L (outputs L f g z) (taken L f g z) =
      (fun t => f t (z.val.1 t),fun v => g v (z.val.2 v)) := by
  refine Prod.ext rfl ?_
  funext v i
  simp only [wire]
  split
  · rename_i h
    exact (z.property h.choose i).trans (congrArg (fun w => g w (z.val.2 w) i) h.choose_spec)
  · rfl

theorem recovers_iff (hl : ∀ i, Function.Injective (fun t => L t i))
    (e : Outside L → A) (u : T × I → A) :
    ((∀ t, ∃ x, f t x = (wire L e u).1 t) ∧ (∀ v, ∃ y, g v y = (wire L e u).2 v)) ↔
    ∃ z : Legal L f g, outputs L f g z = e ∧ taken L f g z = u := by
  constructor
  · rintro ⟨h,k⟩
    choose x hx using h
    choose y hy using k
    have H (t : T) (i : I) : f t (x t) i = g (L t i) (y (L t i)) i := by
      rw [hx,hy,wire_in L hl]; rfl
    refine ⟨⟨(x,y),H⟩,funext fun p => ?_,funext fun j => ?_⟩
    · exact (congrFun (hy p.val.1) p.val.2).trans (wire_out L e u p)
    · exact congrFun (hx j.1) j.2
  · rintro ⟨z,rfl,rfl⟩
    rw [recovers]
    exact ⟨fun t => ⟨z.val.1 t,rfl⟩,fun v => ⟨z.val.2 v,rfl⟩⟩
end Candidate.Row.Net
