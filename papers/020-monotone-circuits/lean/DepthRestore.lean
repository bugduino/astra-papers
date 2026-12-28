import DepthPlan

/-! Terminating successive restorations and composing the entropy and
width bounds along every query history. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical
variable {I M B : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] [Nonempty B] [DecidableEq B] [Nonempty M]
    {C T D : Finset (I × M)} {z : I → B} {Y Q : Cols I M B}
    {X : Rows I M} {x ρ A G τ θ : ℝ} {row col : ℕ → ℝ}
    {N J n k L t i j : ℕ} {p : Finset I} {ok : Permit I M B}

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
lemma mark_size (hs : Inside Q (Source C T z G ok t)) :
    Inside Q (Source C T z G (fun D Y => (D \ T).card = t ∧ ok D Y) t) := by
  intro y hy
  obtain ⟨D,U,h,he⟩ := hs y hy
  exact ⟨D,U,⟨h.frozen,h.pattern,h.fixed,he,h.allow⟩,he⟩

def Restores (I M B : Type) [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] (x ρ A G τ R H : ℝ) (i : ℕ) :=
  ∀ C T (z : I → B) (X : Rows I M) (Y : Cols I M B) p j θ, dom C ⊆ p →
    RowState R C T X → Frozen C T z Y → Mask ρ Y T →
    WidthCap T Y H θ → θ ≤ (x^12)^i →
    Route (Done C T z X Y x A G τ θ p j) p z j

variable (s : Scale (I × M) M B N k x ρ A G τ row col)
include s

theorem Scale.large (hi : i < k) (ih : Restores I M B x ρ A G τ (row i) (col i) i)
    (hx : RowState (row (i+1)) C T X) (hm : Mask ρ Y T) (hp : dom C ⊆ p)
    (hQ : ∀ y, Q.wt y ≤ 2*((N:ℝ)+1) * Y.wt y)
    (hsrc : Inside Q (Source C T z (col (i+1)) (Cheap T Y (col (i+1))) t))
    (ht : x^96 ≤ t) (hn : t ≤ N) (hc : (t:ℝ) ≤ θ) (hθ : θ ≤ (x^12)^(i+1)) (j : ℕ) :
    Route (Done C T z X Y x A G τ θ p j) p z j := by
  obtain ⟨L,n,J,hs,hb,hl⟩ := s.plan i hi t ht hn
  apply (hs.gain s.Nge s.nle (s.row1 _ hi.le) (s.rowMon _ hi) (s.rowM _ hi.le)
    hb s.pos s.lt hx hm hQ (mark_size hsrc) hp j).bind
  rintro q w m ⟨hm,hq,hw,H,D,X',U,Y',hH,hsub,⟨he,hcheap⟩,hx',hy',hmask,hsl,hcost,hycost⟩
  have hbig := s.big
  have hxp : 0 < x := by linarith
  have hbound := next_width s.Nge (s.Gpos.trans_le (s.colCost _ hi).1)
    (s.Gpos.trans_le (s.colCost _ hi.le).1) hl hsl
  have hθ' : (t:ℝ)/x^12 ≤ (x^12)^i := by
    rw [div_le_iff₀ (by positivity),← pow_succ]
    exact hc.trans hθ
  apply (ih _ _ _ _ _ _ _ _ hsub hx' hy' hmask hbound hθ').bind
  rintro q' w' l ⟨hl',hq',hw',C'',T'',X'',Y'',ax,ay,hc',hsub',ht',hst,hx'',hy'',hpaid⟩
  have hcD : (D.card:ℝ) ≤ T.card + θ := by
    rw [hcheap.card,he,Nat.cast_add]
    linarith
  have hycost' := hcheap.2.1
  rw [he] at hycost'
  refine .done ⟨query_charge hbig hc hl.count hm hl',by omega,
    fun u hu => (hw _ hu).trans (hw' _ (by rw [dom,image_union]; exact mem_union_left _ hu)),
    C'',T'',X'',Y'',_,_,subset_union_left.trans hc',hsub',
    cell_charge hbig hc hl.extra ((card_union_le _ _).trans (Nat.add_le_add_left hH _)) hcD ht',
    hst,hcost.trans hx'',(hycost'.trans hycost).trans hy'',?_⟩
  have h₁ : (m:ℝ) ≤ j + (n:ℝ) + J := by exact_mod_cast hm
  have h₂ := hl.paid
  unfold fee at h₂
  linarith only [hpaid,h₂,mul_le_mul_of_nonneg_left h₁ s.tpos]


theorem Scale.restores (hi : i ≤ k) :
    Restores I M B x ρ A G τ (row i) (col i) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro C T z X Y p j θ hp hx hy hm hcap hθ
    have hg := s.Gpos.trans_le (s.colCost _ hi).1
    obtain ⟨t,Q,hn,hQ,hsrc⟩ := select_size s.nle hy hg
    obtain ⟨y,hy'⟩ := Q.some_atom
    obtain ⟨D,U,hseed,he⟩ := hsrc _ hy'
    have hcheap := hseed.allow
    have ht := hcap D U hcheap
    rw [he] at ht
    have hθ0 := (Nat.cast_nonneg t).trans ht
    have hbig := s.big
    have hxp : 0 < x := by linarith
    rcases lt_or_ge (t:ℝ) (x^96) with hsmall|hlarge
    · obtain ⟨X',hst,hx'⟩ := s.small hi hx hseed.frozen hseed.pattern (by rwa [he])
      refine .done ⟨le_add_of_nonneg_right (by positivity),le_rfl,fun _ _ => rfl,
        C,D,X',U,_,_,Subset.rfl,hp,?_,hst,hx',hcheap.cost hg (s.colCost _ hi).2,?_⟩
      · rw [hcheap.card,he,Nat.cast_add]
        linarith
      exact le_rfl
    cases i with
    | zero =>
      rw [pow_zero] at hθ
      have hh : 1 < x^96 := one_lt_pow₀ (by linarith) (by decide)
      linarith
    | succ i =>
      exact s.large hi (ih i (by omega) (by omega)) hx hm hp hQ hsrc hlarge hn ht hθ j

theorem Scale.restore :
    Restore I M B (row k) A G ρ τ ((x^24)⁻¹) (debit x) := by
  intro C T z X Y p j hp hx hy hm
  have hc : WidthCap T Y (col k) N := fun D _ _ =>
    Nat.cast_le.mpr ((card_le_univ _).trans s.nle)
  apply (s.restores le_rfl _ _ _ _ _ p j N hp hx hy hm hc s.cover).bind
  rintro q w l ⟨_,_,_,C',T',X',Y',ax,ay,_,hsub,_,hst,hx',hy',hh⟩
  exact .done ⟨C',T',X',Y',ax,ay,hsub,hst,hx',hy',hh⟩

end Comparison.Depth
