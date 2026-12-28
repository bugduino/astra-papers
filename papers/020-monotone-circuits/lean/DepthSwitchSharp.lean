import DepthTransport

/-! A quantitative switch for an arbitrary collection of available
laws. The witness of availability may depend on all the replies.
We retain the factor m^(-3a/8), even though the lifting theorem only
requires a coarser estimate. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real Lifting Filter
open scoped Classical
variable {x : ℝ} {K H N L n t J k i b : ℕ}

private lemma strong_shrink (hx : 128 ≤ x) (t : ℕ) :
    2 * (t/x^68) ≤ (t/x^48) * (1/(2*x^6)) := by
  have hp : 0 < x := by linarith
  rw [show (t/x^48) * (1/(2*x^6)) = (t:ℝ)/(2*x^54) by ring,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 4*x^54 ≤ x^68 := calc
    _ ≤ x*x^54 := by gcongr; linarith
    _ = x^55 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) t)]

private lemma strong_query (hx : 128 ≤ x) (ht : t ≤ b)
    (hn : n ≤ K*L) (hl : (L:ℝ) ≤ 2*(x^72)⁻¹*t)
    {j l : ℕ} (hj : j ≤ 0+n+H*L) (hq : (l:ℝ) ≤ j+(t/x^48)/x^24) :
    (l:ℝ) ≤ (2*((K:ℝ)+H)+1)*b/x^72 := by
  have h₁ : (j:ℝ) ≤ ((K:ℝ)+H)*L := by
    rw [add_mul]; exact_mod_cast (show j ≤ K*L + H*L by omega)
  have hp : 0 < x := by linarith
  refine hq.trans ((add_le_add_left (show (t/x^48)/x^24 ≤ (b:ℝ)/x^72 from ?_) _).trans ?_)
  · rw [show ((t:ℝ)/x^48)/x^24 = t/x^72 by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have hh : (L:ℝ) ≤ 2*(x^72)⁻¹*b :=
    hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity))
  exact (add_le_add_right (h₁.trans (mul_le_mul_of_nonneg_left hh (by positivity))) _).trans_eq
    (by ring)

variable {I M B : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] [Nonempty B] [DecidableEq B] [Nonempty M]
    {C T D : Finset (I × M)} {z : I → B} {Y Q : Cols I M B}
    {X : Rows I M} {ρ A G τ : ℝ} {row col : ℕ → ℝ}

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private lemma strong_width {G' : ℝ}
    (hx : 128 ≤ x) (hN : 2 ≤ N) (hn : log N ≤ x) (ht : x^96 ≤ t)
    (hJ : 1 ≤ J) (hq : (J:ℝ) ≤ t/x^70)
    (hG : 0 < G) (hg : 0 < G') (he : G/G' = 1+(x^6)⁻¹)
    (hs : PatternSlack G Y T ((N:ℝ)^(6*(J+1)))) :
    WidthCap T Y G' (t/x^48) := by
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hLp : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hnp : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hfee : fee N J ≤ t/x^68 := by
    unfold fee
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hnp) (overhead hx (Nat.cast_nonneg J) hq hn)
    linarith
  have htwo : log 2 ≤ t/x^68 := by
    refine le_trans (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : log 2 ≤ 1) ((one_le_div (by positivity)).mpr ?_)
    exact (pow_le_pow_right₀ h1 (show 68 ≤ 96 by decide)).trans ht
  have hlog : 1/(2*x^6) ≤ log (G/G') := he.symm ▸ log_gain h1
  intro D U hu
  refine le_of_mul_le_mul_right ((hu.size hg hG hN hs).trans ?_)
    (lt_of_lt_of_le (by positivity) hlog)
  exact (show log 2 + fee N J ≤ 2*(t/x^68) by linarith only [htwo,hfee]).trans
    ((strong_shrink hx t).trans (mul_le_mul_of_nonneg_left hlog (by positivity)))


/-- For every positive atom y we may choose a witness to an arbitrary
predicate on available parts. In particular that predicate may retain
the identity of a part in an external family. -/
def LawSwitch (I M B : Type) [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] (R A G₁ G ρ e : ℝ) :=
  ∀ C T (z : I → B) (X : Rows I M) (Q : Cols I M B) (ok : Permit I M B) (b : ℕ),
    RowState R C T X → Mask ρ Q T →
    (∀ y, 0 < Q.wt y → ∃ D U, D.card ≤ b ∧ Seed C T z G₁ ok y D U) →
    Route (fun p w n => (n:ℝ) ≤ e*b ∧ p.card ≤ C.card+n ∧
      ∃ (C' T' : Finset (I × M)) (X' : Rows I M) (Y' : Cols I M B),
        C ⊆ C' ∧ dom C' ⊆ p ∧ Agrees (dom C) z w ∧ T'.card ≤ 2*b ∧
        SubLaw X' X ∧ Stable A G C' T' w X' Y' ∧
        ∃ (D : Finset (I × M)) (U : Cols I M B), D.card ≤ b ∧ ok D U ∧ SubLaw Y' U ∧
          (∃ u, Fixed U D u) ∧ (∀ x, 0 < X'.wt x → Disjoint (free C' x) D))
      (dom C) z 0

private theorem scale_switch (s : Scale (I × M) M B N (i+1) x ρ A G τ row col)
    (hx : 128 ≤ x) (hlog : log N ≤ x) (hK : (K:ℝ)+H ≤ x) (hH : 0 < H)
    (he : col (i+1)/col i = 1+(x^6)⁻¹)
    (hs : ∀ t : ℕ, x^96 ≤ t → t ≤ N → ∃ L n,
      Schedule (I × M) B N (row (i+1)) ρ (col (i+1)) t L n ∧
      n ≤ K*L ∧ (L:ℝ) ≤ 2*(x^72)⁻¹*t ∧
      Budget (row (i+1)) (row i) (cut N (100*L)) (H*L)) :
    LawSwitch I M B (row (i+1)) A (col (i+1)) G ρ ((2*((K:ℝ)+H)+1)/x^72) := by
  intro C T z X Q ok b hrow hm hsrc
  let ok' : Permit I M B := fun D U => D.card ≤ b ∧ ok D U ∧ ∃ u, Fixed U D u
  have hh : 1/2 ≤ mass Q.wt (fun y =>
      ∃ t ≤ N, Source C T z (col (i+1)) ok' t y) := by
    have hu : mass Q.wt (fun _ => True) = 1 := by simp [mass,Q.total]
    refine le_trans (show 1/2 ≤ mass Q.wt (fun _ => True) by rw [hu]; norm_num)
      (mass_subset Q.nn ?_)
    intro y hy _
    obtain ⟨D,U,hD,h⟩ := hsrc y hy
    exact ⟨_,(card_le_univ (D \ T)).trans s.nle,D,U,
      ⟨h.frozen,h.pattern,h.fixed,hD,h.allow,h.frozen.fixed⟩,rfl⟩
  obtain ⟨t,Q',hn,hd,hseed⟩ := pick hh
  obtain ⟨y,hy⟩ := Q'.some_atom
  obtain ⟨D,U,hseed',he'⟩ := hseed y hy
  have ht : t ≤ b := he' ▸ (card_le_card sdiff_subset).trans hseed'.allow.1
  have hxp : 0 < x := by linarith
  rcases lt_or_ge (t:ℝ) (x^96) with hsmall|hlarge
  · obtain ⟨X',hst,hx'⟩ := s.small le_rfl hrow hseed'.frozen hseed'.pattern (by rwa [he'])
    refine .done ⟨by push_cast; positivity,by simp [hrow.card],C,D,X',U,Subset.rfl,Subset.rfl,
      fun _ _ => rfl,?_,hx'.support,hst,D,U,hseed'.allow.1,hseed'.allow.2.1,fun _ => id,hseed'.allow.2.2,hst.row.off⟩
    have := hseed'.allow.1
    omega
  obtain ⟨L,n,hsch,hq,hL,hbud⟩ := hs t hlarge hn
  apply (hsch.gain s.Nge s.nle (s.row1 _ (by omega)) (s.rowMon _ (by omega))
    (s.rowM _ (by omega)) hbud s.pos s.lt hrow hm hd hseed Subset.rfl 0).bind
  rintro p w m ⟨hm,hp,hw,F,E,X',Z,Y',hF,hsub,⟨hE,hZ⟩,hx₁,hy₁,hmask,hsl,hcost,hycost⟩
  have hJ := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n)).trans (qbill hx hK hq hL)
  have hbound := strong_width hx s.Nge hlog hlarge (Nat.mul_pos hH hsch.pos) hJ
    (s.Gpos.trans_le (s.colCost _ le_rfl).1)
    (s.Gpos.trans_le (s.colCost _ (by omega)).1) he hsl
  have hθ : (t:ℝ)/x^48 ≤ (x^12)^i := by
    rw [div_le_iff₀ (by positivity)]
    refine (Nat.cast_le.mpr hn).trans (s.cover.trans ?_)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
  apply (s.restores (show i ≤ i+1 by omega) _ _ _ _ _ _ _ _ hsub hx₁ hy₁ hmask hbound hθ).bind
  rintro p' w' l ⟨hl',hp',hw',C'',T'',X'',Y'',ax,ay,hc',hsub',ht',hst,hx'',hy'',_⟩
  have ht'₁ : (t:ℝ) ≤ b := by exact_mod_cast ht
  refine .done ⟨?_,by rw [hrow.card] at hp; omega,
    C'',T'',X'',Y'',subset_union_left.trans hc',hsub',
    fun u hu' => (hw _ hu').trans (hw' _ (by rw [dom,image_union]; exact mem_union_left _ hu')),
    ?_,fun u h => hcost.support _ (hx''.support _ h),hst,E,Z,hE,hZ.1,
    fun u h => hycost.support _ (hy''.support _ h),hZ.2,?_⟩
  · exact (strong_query hx ht hq hL hm hl').trans_eq (by ring)
  · have hlo : (4:ℝ) ≤ x^48 := (show 4 ≤ x by linarith).trans (by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ x) (show 1 ≤ 48 by decide))
    have hj₁ := hJ.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      (hlo.trans (pow_le_pow_right₀ (by linarith) (by decide))))
    have hj₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) t) (by norm_num) hlo
    have hj₃ : ((E ∪ F).card:ℝ) ≤ (b:ℝ)+(H*L:ℕ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add hE hF)
    exact_mod_cast (show (T''.card:ℝ) ≤ 2*b by linarith)
  exact fun u h => Disjoint.mono (sdiff_subset_sdiff (Subset.refl _) hc') subset_union_left
    (hx₁.off _ (hx''.support _ h))


/-- The factor on the number of fixed cells in the starting part
is a constant times m^(-3a/8), uniformly over all available laws and
all choices of their fixed cells. The constant and exponents can be
chosen before specifying either the width or the alphabet. -/
theorem sharp_switch {D a : ℝ} (hD : 1 ≤ D) (ha : 0 < a) (ha' : a < 1/8) :
    ∃ C ξ ν τ : ℝ, 0 < C ∧ 0 < ξ ∧ 0 < ν ∧ 0 < τ ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → (↑(n*m):ℝ) ≤ (m:ℝ)^D →
        ∀ (B : Type) [Fintype B] [Nonempty B], 2 ≤ Fintype.card B →
          Fintype.card B ≤ (m:ℝ)^τ →
          LawSwitch (Fin n) (Fin m) B ((m:ℝ)^(2*a)) ((m:ℝ)^a)
            (Fintype.card B/(1+((m:ℝ)^(a/32))⁻¹))
            (Fintype.card B/exp ((m:ℝ)^(-ν))) ((m:ℝ)^(-ξ)) (C*(m:ℝ)^(-3*a/8)) := by
  obtain ⟨K,ξ,ν,τ,_,hξ,_,hν₀,hν,hτ,_,hf⟩ := frames hD ha
  have hd : 0 < D := by linarith
  have hα : 0 < a/192 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (D/(a/192*12))
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  rw [div_lt_iff₀ (by positivity),mul_comm] at hk
  let c := a/((k:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (D*100/c)
  have hH0 : 0 < H := by exact_mod_cast (show (0:ℝ) < H from lt_trans (by positivity) hH)
  rw [div_lt_iff₀ hc,mul_comm (H:ℝ)] at hH
  have hu := space_uniform hD hα (by norm_num : (0:ℝ) < 1/16) le_rfl
  have hh := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hg := tendsto_rpow_atTop hα
  refine ⟨2*((K:ℝ)+H)+1,ξ,ν,τ,by positivity,hξ,hν₀,hτ,?_⟩
  filter_upwards [hh.eventually hf, hh.eventually hu,
    hh.eventually (hg.eventually (eventually_ge_atTop 128)),
    hh.eventually (hg.eventually (eventually_ge_atTop ((K:ℝ)+H))),
    hh.eventually (hg.eventually (eventually_ge_atTop ((k:ℝ)+1))),
    hh.eventually ((tendsto_rpow_atTop hc).eventually (eventually_ge_atTop 2)),
    eventually_gt_atTop 1] with m hframe hs hx hKH hkl hr hm n hn hnm B _ _ hb hb'
  haveI : NeZero m := ⟨by omega⟩
  letI : DecidableEq B := Classical.decEq B
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hmn : (m:ℝ) ≤ ↑(n*m) := by exact_mod_cast Nat.le_mul_of_pos_left m hn
  have h := hframe (Fin n × Fin m) B _ (by simp) hmn hnm hb hb'
  have hc' := hs _ hmn hnm
  have hlog := (log_le_log (zero_lt_one.trans hm') hmn).trans hc'.logs.2
  have hs' := scale_of_frame h hm' (M:=Fin m) (by simp) hc'.hn (by simp) hnm
    ha ha' hξ hν rfl hx hKH hc'.logs.2 hlog hkl hk.le hr hH.le hH0
  let x := (m:ℝ)^(a/192)
  cases k with
  | zero => omega
  | succ i =>
    have hp := zero_lt_one.trans hm'
    have hxp : 0 < x := by unfold x; positivity
    have hb' : (0:ℝ) < Fintype.card B := by positivity
    have h1 : 1 ≤ x := by unfold x; linarith
    rw [power_scale hm' (x:=x) rfl 6 (y:=a/32) (by push_cast; ring),
      show -3*a/8 = -(3*a/8) by ring,rpow_neg hp.le (3*a/8),
      power_scale hm' (x:=x) rfl 72 (y:=3*a/8) (by push_cast; ring),
      ← div_eq_mul_inv,← row_top _ _ (i+1),← col_top _ x (i+1)]
    refine scale_switch hs' hx hc'.logs.2 hKH hH0 (col_ratio hb' h1 (by omega)) ?_
    intro t hts htN
    have hts' : (m:ℝ)^(a/2) ≤ t := (power_scale hm' (x:=x) rfl 96
      (by push_cast; ring)).le.trans hts
    have hcol := col_bounds hb' hm' (x:=x) rfl hν h1 hkl
    obtain ⟨L,q,hsc,hq,hl,_⟩ := h.plans _ _ (row_ge hm' ha (i+1) (i+1))
      (hcol (i+1)).1 (hcol (i+1)).2 _ hts' htN
    rw [show -3*a/8 = -(3*a/8) by ring,rpow_neg hp.le (3*a/8),
      power_scale hm' (x:=x) rfl 72 (by push_cast; ring)] at hl
    exact ⟨L,q,hsc,hq,hl,row_budget hm' ha hnm hc'.hn hH.le _ _⟩

end Comparison.Depth
