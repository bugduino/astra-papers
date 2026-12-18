import Paired

/-! Transfer from min-plus circuits with unrestricted subtraction.
Only the final wire must be correct, and only on the indicated domain. -/
namespace Astra.JSS
noncomputable section
open Classical
variable {n m s : ℕ}

/-- The two counters record minima and all internal gates, respectively.
All earlier wires remain available. Even signed constants are admitted. -/
inductive Circuit (I : Type) : ℕ → ℕ → Set (Fn I) → Prop
  | start : Circuit I 0 0 ∅
  | var {m s A} : Circuit I m s A → (i : I) → Circuit I m s (insert (fun x => x i) A)
  | const {m s A} : Circuit I m s A → (c : ℝ) → Circuit I m s (insert (fun _ => c) A)
  | add {m s A f g} : Circuit I m s A → f ∈ A → g ∈ A →
      Circuit I m (s+1) (insert (f+g) A)
  | sub {m s A f g} : Circuit I m s A → f ∈ A → g ∈ A →
      Circuit I m (s+1) (insert (f-g) A)
  | min {m s A f g} : Circuit I m s A → f ∈ A → g ∈ A →
      Circuit I (m+1) (s+1) (insert (fun x => Min.min (f x) (g x)) A)

theorem Circuit.count {I : Type} {A : Set (Fn I)} (hc : Circuit I m s A) : m ≤ s := by
  induction hc <;> omega

/-- Slope is independent of the objective. The threshold may depend on it. -/
def Tracks (f : Fn (Inputs n)) (c : ℝ) (u : Fn (Fin n)) :=
  ∀ w, ∃ T : ℝ, ∀ t ≥ T, f (ray t w) = c*t - u w

variable {f g : Fn (Inputs n)} {c d : ℝ} {u v : Fn (Fin n)}

lemma Tracks.add (hf : Tracks f c u) (hg : Tracks g d v) :
    Tracks (f+g) (c+d) (u+v) := by
  intro w
  obtain ⟨a,ha⟩ := hf w
  obtain ⟨b,hb⟩ := hg w
  refine ⟨max a b,fun t ht => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,ha t (le_max_left _ _ |>.trans ht),
    hb t (le_max_right _ _ |>.trans ht)]
  ring

lemma Tracks.sub (hf : Tracks f c u) (hg : Tracks g d v) :
    Tracks (f-g) (c-d) (u + (-1:ℝ) • v) := by
  intro w
  obtain ⟨a,ha⟩ := hf w
  obtain ⟨b,hb⟩ := hg w
  refine ⟨max a b,fun t ht => ?_⟩
  rw [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha t (le_max_left _ _ |>.trans ht),
    hb t (le_max_right _ _ |>.trans ht)]
  ring

lemma Tracks.left (hf : Tracks f c u) (hg : Tracks g d v) (h : c < d) :
    Tracks (fun x => min (f x) (g x)) c (high u u) := by
  intro w
  obtain ⟨a,ha⟩ := hf w
  obtain ⟨b,hb⟩ := hg w
  refine ⟨max (max a b) ((v w - u w)/(d-c)),fun t ht => ?_⟩
  obtain ⟨hab,ht'⟩ := max_le_iff.mp ht
  obtain ⟨hat,hbt⟩ := max_le_iff.mp hab
  have he := (div_le_iff₀ (sub_pos.mpr h)).mp ht'
  simp only [ha t hat,hb t hbt,high,max_self]
  exact min_eq_left (by linarith)

lemma Tracks.tie (hf : Tracks f c u) (hg : Tracks g c v) :
    Tracks (fun x => min (f x) (g x)) c (high u v) := by
  intro w
  obtain ⟨a,ha⟩ := hf w
  obtain ⟨b,hb⟩ := hg w
  refine ⟨max a b,fun t ht => ?_⟩
  obtain ⟨hat,hbt⟩ := max_le_iff.mp ht
  simp only [ha t hat,hb t hbt,high]
  rcases le_total (u w) (v w) with h|h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _)]
  · rw [max_eq_left h,min_eq_left (sub_le_sub_left h _)]

variable {A : Set (Fn (Inputs n))} {B : Set (Fn (Fin n))}

def Covers (A : Set (Fn (Inputs n))) (B : Set (Fn (Fin n))) :=
  ∀ f ∈ A, ∃ c, ∃ u ∈ B, Tracks f c u

lemma Covers.extend (h : Covers A B) (hf : Tracks f c u) :
    Covers (insert f A) (insert u B) := by
  refine Set.forall_mem_insert.mpr ⟨⟨c,u,Set.mem_insert _ _,hf⟩,?_⟩
  intro g hg
  obtain ⟨d,v,hv,ht⟩ := h g hg
  exact ⟨d,v,Set.mem_insert_of_mem _ hv,ht⟩

lemma Covers.weaken (h : Covers A B) (u : Fn (Fin n)) : Covers A (insert u B) := by
  intro g hg
  obtain ⟨d,v,hv,ht⟩ := h g hg
  exact ⟨d,v,Set.mem_insert_of_mem _ hv,ht⟩

theorem Circuit.simulate (hc : Circuit (Inputs n) m s A) :
    ∃ B, Signed (Fin n) m B ∧ Covers A B := by
  induction hc with
  | start => exact ⟨_,.start,by simp [Covers]⟩
  | var _ j ih =>
    obtain ⟨B,hB,h⟩ := ih
    rcases j with ⟨i,_|_⟩
    · exact ⟨_,hB.const 0,h.extend (c:=1) (fun w => ⟨0,fun t _ => by simp [ray,prices]⟩)⟩
    · exact ⟨_,hB.var i,h.extend (c:=1) (fun w => ⟨0,fun t _ => by simp [ray,prices]⟩)⟩
  | const _ a ih =>
    obtain ⟨B,hB,h⟩ := ih
    exact ⟨_,hB.const (-a),h.extend (c:=0) (fun w => ⟨0,fun t _ => by ring⟩)⟩
  | add _ hf hg ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨c,u,hu,tu⟩ := h _ hf
    obtain ⟨d,v,hv,tv⟩ := h _ hg
    exact ⟨_,hB.add hu hv,h.extend (tu.add tv)⟩
  | sub _ hf hg ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨c,u,hu,tu⟩ := h _ hf
    obtain ⟨d,v,hv,tv⟩ := h _ hg
    exact ⟨_,(hB.scale hv (-1)).add (Set.mem_insert_of_mem _ hu) (Set.mem_insert _ _),
      (h.weaken _).extend (tu.sub tv)⟩
  | min _ hf hg ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨c,u,hu,tu⟩ := h _ hf
    obtain ⟨d,v,hv,tv⟩ := h _ hg
    rcases lt_trichotomy c d with hl|he|hr
    · exact ⟨_,hB.max hu hu,h.extend (tu.left tv hl)⟩
    · subst d
      exact ⟨_,hB.max hu hv,h.extend (tu.tie tv)⟩
    · have ht := tv.left tu hr
      simp only [min_comm] at ht ⊢
      exact ⟨_,hB.max hv hv,h.extend ht⟩

variable {F : Finset (V (Fin n))}

/-- Only positive prices are needed. Compare the output at two large shifts. -/
theorem transfer (hb : Binary F) (ne : F.Nonempty) (hc : Circuit (Inputs n) m s A)
    (hf : f ∈ A) (he : ∀ x, (∀ j, 0 < x j) → f x = poly F ne x) :
    ∃ B, Signed (Fin n) m B ∧ Study.optimum F ne ∈ B := by
  obtain ⟨B,hB,h⟩ := hc.simulate
  obtain ⟨c,u,hu,ht⟩ := h f hf
  suffices u = Study.optimum F ne from ⟨B,hB,this ▸ hu⟩
  funext w
  obtain ⟨a,ha⟩ := ht w
  obtain ⟨b,hb'⟩ := ray_positive w
  have eq : ∀ t ≥ max a b, c*t - u w = (n:ℝ)*t - Study.optimum F ne w := by
    intro t htm
    obtain ⟨hat,hbt⟩ := max_le_iff.mp htm
    rw [← ha t hat,he _ (hb' t hbt),ray_formula hb ne]
  have e₀ := eq _ le_rfl
  have e₁ := eq (max a b + 1) (by linarith)
  have ec : c = (n:ℝ) := by linarith
  rw [ec] at e₀
  linarith

/-- The gate grammar can realize each sum using variables and zero. -/
lemma sum_wires (E : Finset (Inputs n)) (hc : Circuit (Inputs n) m s A) :
    ∃ k B, Circuit (Inputs n) m k B ∧ A ⊆ B ∧ (fun x => ∑ j ∈ E, x j) ∈ B := by
  induction E using Finset.induction_on with
  | empty => exact ⟨_,_,hc.const 0,Set.subset_insert _ _,by simp⟩
  | @insert j E hj ih =>
    obtain ⟨k,B,hB,hAB,hf⟩ := ih
    refine ⟨_,_,(hB.var j).add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hf),
      hAB.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)),?_⟩
    exact Set.mem_insert_iff.mpr (Or.inl (funext fun x => Finset.sum_insert hj))

/-- Build the target by extending any program. The added gates need no subtraction. -/
theorem realizable (F : Finset (V (Fin n))) (ne : F.Nonempty) (hc : Circuit (Inputs n) m s A) :
    ∃ m' s' B, Circuit (Inputs n) m' s' B ∧ A ⊆ B ∧ poly F ne ∈ B := by
  induction F using Finset.induction_on with
  | empty => simp at ne
  | @insert y G _ ih =>
    by_cases h : G.Nonempty
    · obtain ⟨m',s',B,hB,hAB,hg⟩ := ih h
      obtain ⟨k,C,hC,hBC,hy⟩ := sum_wires (positions y) hB
      refine ⟨_,_,_,hC.min hy (hBC hg),(hAB.trans hBC).trans (Set.subset_insert _ _),?_⟩
      apply Set.mem_insert_iff.mpr
      left
      funext x
      simp only [poly,Finset.image_insert]
      exact (Finset.min'_insert (term y x) _ (h.image (fun z => term z x))).trans (min_comm _ _)
    · have hG := Finset.not_nonempty_iff_eq_empty.mp h
      subst G
      obtain ⟨k,C,hC,hAC,hy⟩ := sum_wires (positions y) hc
      refine ⟨_,_,_,hC,hAC,?_⟩
      have he : poly (insert y ∅) ne = term y := by funext x; simp [poly]
      rw [he]
      exact hy

theorem table_bound (hn : Scales.threshold ≤ n) (hc : Circuit (Inputs n) m s A)
    (hf : f ∈ A) (he : ∀ x, (∀ j, 0 ≤ x j) → f x = poly (Study.words n) (Study.inhabited n) x) :
    n^4 ≤ (2^103 * m * (Nat.log 2 n)^3)^3 ∧ m ≤ s := by
  obtain ⟨_,hs,ho⟩ := transfer (Study.binary n) (Study.inhabited n) hc hf
    (fun x hx => he x (fun j => (hx j).le))
  exact ⟨Study.exact_signed hn hs ho,hc.count⟩

/-- For every fixed multiple of the *actual* number of inputs, the
minimum-gate count exceeds it at every sufficiently large table length. -/
theorem superlinear (C : ℕ) :
    ∃ D, ∀ n ≥ D, ∀ (m s : ℕ) (A : Set (Fn (Inputs n))) (f : Fn (Inputs n)),
      Circuit _ m s A → f ∈ A →
      (∀ x, (∀ j, 0 ≤ x j) → f x = poly (Study.words n) (Study.inhabited n) x) →
      C * Fintype.card (Inputs n) < m ∧ m ≤ s := by
  let K : ℕ := (2^103 * (C*2))^3
  refine ⟨max Scales.threshold (2^(4096+K)),?_⟩
  intro n hn m s A f hc hf he
  obtain ⟨ht,hpow⟩ := max_le_iff.mp hn
  obtain ⟨hb,hms⟩ := table_bound ht hc hf he
  refine ⟨?_,hms⟩
  rw [arity]
  by_contra! hsmall
  let L := Nat.log 2 n
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hpow
  have hl : 4096 + K ≤ L := Nat.le_log_of_pow_le (by decide) hpow
  have hL : 0 < L := by omega
  have hgap : K * L^9 < n := calc
    K * L^9 < L * L^9 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = L^10 := by ring
    _ ≤ L^16 := Nat.pow_le_pow_right hL (by decide)
    _ ≤ 2^256 * L^16 := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2^L := Scales.polynomial_gap (by omega)
    _ ≤ n := Nat.pow_log_le_self _ hn'.ne'
  apply (lt_irrefl (n^4))
  calc
    n^4 ≤ (2^103 * m * L^3)^3 := hb
    _ ≤ (2^103 * (C*(2*n)) * L^3)^3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsmall)) _
    _ = K * L^9 * n^3 := by unfold K; ring
    _ < n * n^3 := Nat.mul_lt_mul_of_pos_right hgap (by positivity)
    _ = n^4 := by ring

theorem flagged_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ D, ∀ L ≥ D, ∀ (m s : ℕ) (A : Set (Fn (Inputs (5*L+1)))) (f : Fn (Inputs (5*L+1))),
      Circuit _ m s A → f ∈ A →
      (∀ x, (∀ j, 0 ≤ x j) → f x = poly (CNF.flagged L) (Study.flagged_inhabited L) x) →
      (5*(L:ℝ)+1)^(Rate.alpha-ε) ≤ m ∧ m ≤ s := by
  obtain ⟨D,hD⟩ := Study.exact_encoded_sat ε hε
  refine ⟨D,fun L hL m s A f hc hf he => ?_⟩
  obtain ⟨_,hs,ho⟩ := transfer (CNF.binary_flagged L) (Study.flagged_inhabited L) hc hf
    (fun x hx => he x (fun j => (hx j).le))
  exact ⟨hD L hL m _ hs ho,hc.count⟩

end
end Astra.JSS
