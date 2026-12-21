import Dimensions
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i N B : α → ℕ}
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Astra.Finite.orderedLines

theorem cubeLines (z : Dimensions Γ i) :
    Lines Γ (fun x => (Cubic.canonical (i x)).c) (fun x => (Cubic.canonical (i x)).f) := by
  intro β Δ g e j hj
  have ht : Fast Γ (fun x => t (i x)) := z.t'.length
  have st : Small Γ (fun x => t (i x)) := z.t'.bound
  have out := lines (k:=fun y => v (i (g y))) (t:=fun y => t (i (g y))) (r:=fun y => b (i (g y)))
    (e.fast (a:=fun x => t (i x)) ht) (e.small (a:=fun x => t (i x)) st)
    (fun y => vp _) (fun y => z.t'.pos (g y))
    (fun y => (Nat.le_mul_of_pos_right _ (Cubic.scale (i (g y))).ap).trans (Cubic.scale _).ba)
    (fun _ => (Cubic.scale _).kt) (fun _ => (Cubic.scale _).scale) j hj
  exact out

def entries {i : ℕ} (x : X i) (w : I i → Bool) (u : Row (q i) (b i) (a i)) :=
  let s := Cubic.canonical i
  viewSum (s.routes x.1) (byTap s.c s.f (a:=a i) (fun _ => id) x.2) w u

theorem cubeView (z : Dimensions Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y)))
    (w : ∀ y, I (i y) → Bool) (hw : Access Γ w)
    (r : ∀ y, Row (q (i y)) (b (i y)) (a (i y))) (hr : Fast Γ (fun y => Radix.key _ (r y))) :
    Fast Γ (fun y => entries (x y) (w y) (r y)) := by
  have ht : Fast Γ (fun x => t (i x)) := z.t'.length
  have hw' := z.halves (x:=x) u
  refine viewTime (fun y => (Cubic.canonical (i y)).routes (x y).1)
    (fun y => (Cubic.canonical (i y)).c) (fun y => (Cubic.canonical (i y)).f)
    (fun y _ => (x y).2) w r z.k z.t' z.q'.length z.a'.length hw hr (cubeLines z) ?_ ?_ z.b'.length
  · intro β Δ g e l j hl hj
    exact routes (r:=fun y => Cubic.e (i (g y))) (x:=fun y => (x (g y)).1)
      (fun y => z.t'.pos (g y)) (fun y => (Cubic.scale (i (g y))).slots)
      (fun y => (Cubic.scale (i (g y))).pad) (z.m.extend e) (z.d'.extend e)
      (z.l.extend e) (e.fast (a:=fun x => t (i x)) ht) (e.fast hw'.1) l j hl hj (e.small (a:=fun x => q (i x)) z.q'.bound)
  · intro β Δ g e l hl j hj
    exact Fast.entry (v:=fun y => (x (g y)).2) (i:=j) (e.fast hw'.2) hj
      (e.fast z.tap.length) (e.small z.tap.bound) (e.fast (a:=fun x => t (i x)^100) (ht.pow 100))

end
end PriceTime
