import DepthSplit

/-! Accounting for the simulation. The charging rate is τ per query and
D per protocol bit. The residual entropy costs have weights 1 and κ. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical

variable {I M B A : Type} [Fintype I] [Fintype M] [Fintype B]
  [DecidableEq I] [DecidableEq M] [Nonempty M] [Nonempty B]
  {C T : Finset (I × M)} {z : I → B} {X : Rows I M}
  {Y : Cols I M B} {G γ R L τ κ σ D r : ℝ} {N : ℕ}

def Restore (I M B : Type) [Fintype I] [Fintype M] [Fintype B]
    [DecidableEq I] [DecidableEq M] (L R G r τ κ σ : ℝ) :=
  ∀ C T (z : I → B) (X : Rows I M) (Y : Cols I M B) p (j : ℕ), dom C ⊆ p →
    RowState L C T X → Frozen C T z Y → Mask r Y T →
    Route (fun q w n => ∃ C' T' X' Y' ax ay, dom C' ⊆ q ∧ Stable R G C' T' w X' Y' ∧
        Cost X X' C.card C'.card ax ∧ Cost Y Y' T.card T'.card ay ∧
        ax + κ*ay + τ*n ≤ σ + τ*j) p z j

structure Rates (M : Type) [Fintype M] (N : ℕ) (R L γ r τ κ σ D : ℝ) : Prop where
  Npos : 0 < N
  Rpos : 0 < R
  Lpos : 0 < L
  gpos : 0 < γ
  glt : γ < 1
  hit : (rounds N : ℝ)*2^24 ≤ r*(R/2*γ)
  rle : r ≤ 1
  tpos : 0 ≤ τ
  kpos : 0 ≤ κ
  kle : κ ≤ 1
  Dpos : 0 ≤ D
  query : τ + κ*6*log N ≤ log ((Fintype.card M : ℝ)/L)
  budget : log 2 - log (1-γ) + κ*6*log N + σ ≤ D

omit [Nonempty M] [DecidableEq M] in
lemma Rates.leaf (h : Rates M N R L γ r τ κ σ D) :
    (rounds N : ℝ)*2^24 ≤ r*R := by
  have hr := pos_of_mul_pos_left (lt_of_lt_of_le
    (by unfold rounds; positivity) h.hit) (by have := h.Rpos; have := h.gpos; positivity)
  exact h.hit.trans (mul_le_mul_of_nonneg_left (by nlinarith [h.Rpos,h.glt]) hr.le)

omit [Nonempty M] [DecidableEq M] in
lemma Rates.charge (h : Rates M N R L γ r τ κ σ D) (u v : ℕ) (hu : u ≤ v)
    {dx dy ax ay : ℝ} {n : ℕ}
    (half : dx + κ*dy ≤ log 2) (rest : ax + κ*ay + τ*n ≤ σ + τ*u) :
    (dx + (-log (1-γ) - v * log ((Fintype.card M : ℝ)/L)) + ax) +
      κ*(dy + (6*(v+1 : ℝ)*log N) + ay) + τ*n ≤ D := by
  linarith only [half,rest,h.budget,mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr hu) h.tpos,
    mul_le_mul_of_nonneg_left h.query (Nat.cast_nonneg (α := ℝ) v)]

theorem Stable.send [DecidableEq B] (h : Stable R G C T z X Y)
    (hn : Fintype.card (I × M) ≤ N) (rates : Rates M N R L γ r τ κ σ D)
    (hp : PostTest N r G I M B) (hr : Restore I M B L R G r τ κ σ)
    (bit : Speaker (I → M) (I × M → B) Bool) :
    Route (fun q w n => ∃ b C' T' X' Y' ax ay,
        dom C' ⊆ q ∧ Stable R G C' T' w X' Y' ∧
        Cost X X' C.card C'.card ax ∧ Cost Y Y' T.card T'.card ay ∧
        ax + κ*ay + τ*n ≤ D ∧
        ∀ x y, 0 < X'.wt x → 0 < Y'.wt y → bit.read x y = b)
      (dom C) z 0 := by
  obtain ⟨b,X₁,Y₁,dx,dy,hx,hy,hhalf,hs,hf,hsl,hsend⟩ :=
    h.half rates.Rpos rates.kle bit
  obtain ⟨F,X₂,hrow,hcost,hanswer⟩ := first_group hs hf hsl (half_pos rates.Rpos)
    rates.Lpos rates.gpos rates.glt hn rates.Npos rates.hit rates.rle hp
  apply Route.batch (dom F)
  intro w hw
  obtain ⟨Y₂,hf',hm,hy'⟩ := hanswer w hw
  rw [zero_add]
  apply (hr _ _ _ _ _ (dom C ∪ dom F) (dom F).card
    (by rw [dom,image_union]; exact Subset.rfl) hrow hf' hm).bind
  rintro q u n ⟨C',T',X',Y',ax,ay,hsub,hst,hx₂,hy₂,hcharge⟩
  refine .done ⟨b,C',T',X',Y',_,_,hsub,hst,(hx.trans hcost).trans hx₂,
    (hy.trans hy').trans hy₂,rates.charge _ _ card_image_le hhalf hcharge,?_⟩
  exact fun x y h₁ h₂ => hsend _ _ (hcost.support _ (hx₂.support _ h₁))
    (hy'.support _ (hy₂.support _ h₂))

variable [DecidableEq B] {S : (I → B) → A → Prop} {a b : ℝ}

theorem simulate (hn : Fintype.card (I × M) ≤ N) (rates : Rates M N R L γ r τ κ σ D)
    (hp : PostTest N r G I M B) (hr : Restore I M B L R G r τ κ σ)
    (P : Protocol (I → M) (I × M → B) A)
    (h : Stable R G C T z X Y) (hx : Bound X C.card a) (hy : Bound Y T.card b)
    (hc : ∀ x y, 0 < X.wt x → 0 < Y.wt y → liftIndex S x y (P.run x y)) :
    ∃ Q : Query I B A, τ * Q.cost ≤ D * P.cost + a + κ*b ∧
      ∀ u, Agrees (dom C) z u → S u (Q.run u) := by
  induction P generalizing X Y C T z a b with
  | answer ans =>
    obtain ⟨ha,hb⟩ := h.nonneg hx hy
    refine ⟨.answer ans,by simp [Query.cost,Protocol.cost,add_nonneg ha
      (mul_nonneg rates.kpos hb)],?_⟩
    intro w hw
    obtain ⟨x,y,hx',hy',he⟩ := h.completion hn rates.Rpos rates.leaf rates.rle hp w hw
    have hh := hc _ _ hx' hy'
    rw [liftIndex,show (fun i => y (i,x i)) = w from funext he] at hh
    exact hh
  | send bit next ih =>
    have step := h.send hn rates hp hr bit
    have h₁ : ∃ Q : Query I B A, τ * ((0:ℕ) + (Q.cost : ℝ)) ≤
        D * (Protocol.send bit next).cost + a + κ*b ∧
        ∀ u, Agrees (dom C) z u → S u (Q.run u) := by
      apply step.to_tree rates.tpos
      rintro q w n ⟨c,C',T',X',Y',ax,ay,hsub,hst,hx',hy',hcharge,hsend⟩
      obtain ⟨Q,hcost,hQ⟩ := ih c hst (hx.step hx') (hy.step hy') (by
        intro x y px py
        have hh := hc _ _ (hx'.support _ px) (hy'.support _ py)
        rwa [Protocol.run,hsend _ _ px py] at hh)
      refine ⟨Q,?_,fun u hu => hQ u (fun i hi => hu i (hsub hi))⟩
      rw [Protocol.cost,Nat.cast_add,Nat.cast_one]
      have hnext := Finset.le_sup (f:=fun i => (next i).cost) (mem_univ c)
      linarith only [hcharge,hcost,mul_le_mul_of_nonneg_left
        (Nat.cast_le (α := ℝ) |>.mpr hnext) rates.Dpos]
    simpa using h₁

theorem initial (z : I → B) (hR : 0 < R) (hG : 0 < G)
    (hr : R ≤ Fintype.card M) (hg : G ≤ Fintype.card B) :
    Stable R G (∅ : Finset (I × M)) ∅ z (Law.uniform _) (Law.uniform _) := by
  have hh : Cap G (Law.uniform (I × M → B)).wt (Frag.rest pointers ∅) := by
    simpa only [show Frag.rest pointers (∅ : Finset ((I × M) × B)) = pointers from funext (fun x => sdiff_empty)] using (cap_weaken
      (pointer_cap (J := I × M) (M := B)) hG hg)
  refine ⟨⟨by simp,by simp,?_⟩,⟨Subset.rfl,⟨fun _ => Classical.arbitrary B,
    by simp [Fixed]⟩,by simp [answers,Fixed]⟩,?_⟩
  · simpa only [show free (∅ : Finset (I × M)) = pointers from funext (fun x => sdiff_empty)] using (cap_weaken (pointer_cap (J := I) (M := M)) hR hr)
  · exact cap_pattern hh (Law.uniform _).total (by simp)

theorem deterministic_lower (hn : Fintype.card (I × M) ≤ N)
    (rates : Rates M N R L γ r τ κ σ D)
    (hp : PostTest N r G I M B) (hr : Restore I M B L R G r τ κ σ)
    (hG : 0 < G) (hrm : R ≤ Fintype.card M) (hg : G ≤ Fintype.card B)
    (hS : ∀ z, ∃ a, S z a) :
    τ * dq hS ≤ D * dc M hS := by
  obtain ⟨P,hP,hc⟩ := comm_spec M hS
  have h := initial (I := I) (fun _ => Classical.arbitrary B) rates.Rpos hG hrm hg
  obtain ⟨Q,hq,hQ⟩ := simulate (S := S) hn rates hp hr P h
    (by simpa using (Bound.initial (V := I) (D := M)))
    (by simpa using (Bound.initial (V := I × M) (D := B))) (fun x y _ _ => hP x y)
  have he := query_le (D:=Q) hS (fun z => hQ _ (by simp [dom,Agrees]))
  simp only [mul_zero,add_zero] at hq
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) rates.tpos).trans
    (hq.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) rates.Dpos))

end Comparison.Depth
