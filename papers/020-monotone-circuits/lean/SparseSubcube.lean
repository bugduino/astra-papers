import SparseIndexCost

/-! The retained Bob set is a single subcube witness for one Alice row.
All free output strings occur, with one common word on the fixed rows. -/
noncomputable section
namespace Sparse.Index
open Finset Real
open scoped Classical
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {R z : ℝ} {X A : Finset (I → M)} {Y B : Finset (I × M → Bool)}
  {T F : Finset (I × M)}

def output (x : I → M) (y : I × M → Bool) (i : I) := y (i,x i)

def Cube (x : I → M) (B : Finset (I × M → Bool)) (J : Finset I) :=
  ∃ a : I → Bool, ∀ w : I → Bool, (∃ y ∈ B, output x y = w) ↔ ∀ i ∈ J, w i = a i

omit [Fintype M] in
theorem Valid.rows (v : Valid X Y A B T F) {x : I → M} (hx : x ∈ A) :
    (F.image Prod.fst).card = F.card ∧
    ∀ i, i ∈ F.image Prod.fst ↔ (i,x i) ∈ T := by
  have hp (p : I × M) (h : p ∈ F) : x p.1 = p.2 ∧ p ∈ T := by
    rw [←v.ptr x hx] at h
    exact ⟨(Frag.pointer_mem x _).mp (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  constructor
  · exact card_image_iff.mpr fun p hp' q hq h => Prod.ext h
      (((hp p hp').1.symm.trans (congrArg x h)).trans (hp q hq).1)
  · intro i
    constructor
    · intro hi
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hi
      rw [(hp p hp').1]
      exact (hp p hp').2
    · intro hi
      apply mem_image.mpr
      refine ⟨(i,x i),?_,rfl⟩
      rw [←v.ptr x hx]
      exact mem_inter.mpr ⟨(Frag.pointer_mem x _).mpr rfl,hi⟩

theorem Valid.cube (v : Valid X Y A B T F) {x : I → M} (hx : x ∈ A)
    (hs : Frag.Shatter (fun y => 0 < (unif B v.neB).wt y) T (row T x)) :
    Cube x B (F.image Prod.fst) := by
  obtain ⟨y₀,hy₀⟩ := v.neB
  have hi := (v.rows hx).2
  refine ⟨output x y₀,fun w => ⟨?_,?_⟩⟩
  · rintro ⟨y,hy,rfl⟩ i h
    exact v.bit y hy y₀ hy₀ (i,x i) ((hi i).mp h)
  · intro h
    obtain ⟨y,hy,hw⟩ := hs (fun j => w j.1)
    have hy' := unif_mem v.neB hy
    refine ⟨y,hy',?_⟩
    funext i
    by_cases hT : (i,x i) ∈ T
    · exact (v.bit y hy' y₀ hy₀ _ hT).trans (h i ((hi i).mpr hT)).symm
    · exact hw (i,x i) (mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨(Frag.pointer_mem x _).mpr rfl,hT⟩,hT⟩)

def Conclusion (η R : ℝ) (X : Finset (I → M)) (Y : Finset (I × M → Bool)) :=
  ∃ x ∈ X, ∃ B ⊆ Y, B.Nonempty ∧ ∃ J : Finset I,
    J.card*logb 2 (Fintype.card M/R) ≤ cost η R X Y ∧ Cube x B J

def Ready (N : ℕ) (α z : ℝ) :=
  ∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U]
    (P : Comparison.Law U) (r : U → Finset V), Fintype.card V ≤ N →
    Frag.Cap ((N:ℝ)^α) P.wt r → ∀ (T : Finset V) (Q : Comparison.Law (V → Bool)),
    Comparison.Pattern z⁻¹ Q T →
    ∃ x, 0 < P.wt x ∧ Frag.Shatter (fun y => 0 < Q.wt y) T (r x)

theorem subcube {α : ℝ} {N : ℕ} (h : Ready N α z) (hz : 1/2 < z)
    (hN : 0 < N) (hn : Fintype.card I * Fintype.card M ≤ N)
    (hm : 0 < (Fintype.card M:ℝ)) (hR : (N:ℝ)^α ≤ R)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    Conclusion (logb 2 (2*z)) R X Y := by
  have hL : 0 < (N:ℝ)^α := by positivity
  have hr := hL.trans_le hR
  obtain ⟨A,B,T,F,v,hbest⟩ := best_exists hX hY R (charge R z)
  have hp := hbest.pattern v hr hz
  have hs := hbest.spread v hr (charge_pos hr hz).le hL hR
  obtain ⟨x,hx,hs'⟩ := h (unif A v.neA) (row T) (by simpa using hn) hs T (unif B v.neB) hp
  have hx' := unif_mem v.neA hx
  refine ⟨x,v.ax hx',B,v.by',v.neB,F.image Prod.fst,?_,v.cube hx' hs'⟩
  rw [(v.rows hx').1]
  exact hbest.cost_le v hX hY hm hr hz

end Sparse.Index
