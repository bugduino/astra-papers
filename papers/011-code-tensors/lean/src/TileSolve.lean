import TileLink
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type} [Fintype I] [DecidableEq I]
  (w : T → I → A) (L : T → I → V)
  (f : T → X → I → A) (g : V → Y → I → A)
  (D : Finset I) (o : I ↪ ℕ)
variable (b : ∀ t, Function.Bijective (fun x => readRows D (f t x)))
  (c : ∀ v, Dual.Backward (g v) D o) (e : V → I → A)

theorem wiring (hl : ∀ i, Function.Injective (fun t => L t i))
    (x : T → X) (y : V → Y) :
    Wired L f g D e x y ↔
      update L f g D o b c e x = x ∧ fill L f g D o c e x = y := by
  constructor
  · intro h
    have H : fill L f g D o c e x = y := by
      funext v
      apply (c v).1.1
      funext j
      change g v (fill L f g D o c e x v) j.val = g v (y v) j.val
      rw [check_free L f g D o c e x v j.val j.property]
      by_cases hj : ∃ t, L t j.val = v
      · obtain ⟨t,ht⟩ := hj
        subst v
        rw [from_tile L f hl]
        exact h.1 _ _
      rw [matchAt,dif_neg hj]
      exact (h.2 v _ j.property hj).symm
    refine ⟨?_,H⟩
    funext t
    apply (b t).1
    funext i
    change f t (update L f g D o b c e x t) i.val = f t (x t) i.val
    rw [tile_free L f g D o b c e x t i.val i.property,H]
    exact (h.1 _ _).symm
  · rintro ⟨hx,rfl⟩
    constructor
    · intro t i
      by_cases hi : i ∈ D
      · have E := tile_free L f g D o b c e x t i hi
        rwa [hx] at E
      rw [check_free L f g D o c e x _ i (mem_compl.mpr hi),from_tile L f hl]
    · intro v j hj hn
      rw [check_free L f g D o c e x v j hj,matchAt,dif_neg hn]

include b c in
theorem solve [Fintype T] [Nonempty X] (hl : ∀ i, Function.Injective (fun t => L t i))
    (r : T → ℕ) (step : ∀ t i s j, L s j = L t i → o i < o j → r s < r t) :
    ∃! z : (T → X) × (V → Y), Wired L f g D e z.1 z.2 := by
  obtain ⟨x,hx,H⟩ := unique r _ (triangular L f g D o b c e r step)
  refine ⟨(x,fill L f g D o c e x),(wiring L f g D o b c e hl _ _).mpr ⟨hx,rfl⟩,?_⟩
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv⟩ := (wiring L f g D o b c e hl u v).mp h
  exact Prod.ext (H u hu) (by change v = _; rw [← hv,H u hu])
end Candidate.Row.Net
