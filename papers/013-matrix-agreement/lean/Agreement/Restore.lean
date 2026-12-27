import Agreement.Cover
import Agreement.Tensor

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F : Type} [Field F] [Fintype F] {n j : ℕ}

def gap (D : Submodule F (Mat F n)) := (n:ℝ)^2 - finrank F D
omit [Fintype F] in
theorem gap_bound {D S : Submodule F (Mat F n)}
    (h : n*n ≤ finrank F S + j*(n*n-finrank F D)) : gap S ≤ j*gap D := by
  have hd := D.finrank_le
  rw [dimMat] at hd
  have e := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_mul] at e
  unfold gap
  linarith

omit [Fintype F] in
theorem gap_top {D : Submodule F (Mat F n)} (h : gap D ≤ 0) : D = ⊤ := by
  have he : (n:ℝ)*n ≤ finrank F D := by unfold gap at h; linarith
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm D.finrank_le (by rw [dimMat];exact_mod_cast he)

omit [Fintype F] in
@[simp] theorem top_gap : gap (⊤ : Submodule F (Mat F n)) = 0 := by
  simp [gap,dimMat,sq]

variable {D S C : Submodule F (Mat F n)} {b s α : ℝ}

theorem Triple.restore (h : Triple D S C b) (hd : gap D ≤ (1-α)*(n:ℝ)^2)
    (hj : 3 ≤ ((j:ℝ)*α-2)*n-7*j) :
    ∃ V W : Submodule F (Mat F n), gap V ≤ j*gap S ∧ gap W ≤ j*gap C ∧
      Triple ⊤ V W (j*b) := by
  have he : α*n*n ≤ (finrank F D:ℝ) := by unfold gap at hd; linarith
  obtain ⟨L,R,u,_,hu,eq⟩ := covering D he hj
  obtain ⟨V,hv,hV⟩ := restrict_all (fun i => LinearMap.mulLeft F (R i)) S
  obtain ⟨W,hw,hW⟩ := restrict_all (fun i => LinearMap.mulRight F (L i)) C
  refine ⟨V,W,gap_bound hv,gap_bound hw,?_⟩
  obtain ⟨I,fi,l,m,z,hb,rep⟩ := h
  refine ⟨Fin j × I,inferInstance,fun t => (l t.2).comp (u t.1),
    fun t => (m t.2).comp (LinearMap.mulLeft F (R t.1)),
    fun t => (z t.2).comp (LinearMap.mulRight F (L t.1)),?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · intro A _ X hx Z hz
    rw [restore_trace L R (fun i => u i A) A X Z (eq A),Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ =>
      rep (u i A) (hu i A) (R i * X) (hV X hx i) (Z * L i) (hW Z hz i)

theorem Triple.finish (h : Triple D S C b) (sg : 0 < s) (sn : 96 ≤ s*n) (hn : 96 ≤ (n:ℝ))
    (hd : gap D ≤ (1-99*s/100)*n^2)
    (hs : gap S ≤ (s/50)*n^2) (hc : gap C ≤ (s/50)*n^2)
    (j3 : 3 ≤ (j:ℝ)*s) (j4 : (j:ℝ)*s ≤ 4) :
    Triple (F:=F) (n:=n) ⊤ ⊤ ⊤ (9*j*b) := by
  have h1 := first_translates s n j sg (by linarith) (by linarith) j3 j4
  have h2 : (3:ℝ) ≤ (((3:ℕ):ℝ)*(1-3*(4/50:ℝ))-2)*n - 7*(3:ℕ) := by
    norm_num
    linarith [later_translates n hn]
  obtain ⟨V,W,hv,hw,t⟩ := h.restore hd h1
  have first {A B : Submodule F (Mat F n)} (x : gap A ≤ j*gap B)
      (y : gap B ≤ (s/50)*n^2) : gap A ≤ (4/50)*(n:ℝ)^2 := by
    nlinarith only [x,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg j : (0:ℝ) ≤ j),
      mul_le_mul_of_nonneg_right j4 (sq_nonneg (n:ℝ))]
  have v : gap V ≤ (1-(1-3*(4/50:ℝ)))*n^2 := by
    nlinarith only [first hv hs,sq_nonneg (n:ℝ)]
  obtain ⟨W',D',hw',hd',t'⟩ := t.cycle.restore v h2
  rw [top_gap,mul_zero] at hd'
  rw [gap_top hd'] at t'
  have w : gap W' ≤ (1-(1-3*(4/50:ℝ)))*n^2 := by
    norm_num at hw'
    linarith only [first hw hc,hw']
  obtain ⟨A,B,ha,hb,t''⟩ := t'.cycle.restore w h2
  rw [top_gap,mul_zero] at ha hb
  rw [gap_top ha,gap_top hb] at t''
  convert t'' using 1
  push_cast
  ring

end
end Agreement
