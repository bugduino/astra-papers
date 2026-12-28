import MeetColumns

/-! The matching triangle argument at finite parameters. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag
open scoped Classical
variable {V E X B L : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype L]
  {G : Graph V E} {t k m : ℕ} {R R₂ r p q q' β z δ : ℝ} {μ : X → ℝ}
  {row : X → Finset E} {Y : (V → B) → Prop} {o : B}

def State (G : Graph V E) (row : X → Finset E) (Y : (V → B) → Prop) (o : B)
    (p r : ℝ) (t k : ℕ) (P : Law X) (Q : Law (V → B)) :=
  Inside Q Y ∧ ∃ (C : Finset E) (D J : Finset V), C.card ≤ k ∧ D.card ≤ t ∧
    Covered G C J ∧ Cap (8*r) P.wt (Frag.rest row C) ∧
    Inside P (fun x => Disjoint (Frag.rest row C x) (interior G D)) ∧
    Inside Q (fun y => J ⊆ Hits o y) ∧ Admits Q o D J p

def Task (G : Graph V E) (row : X → Finset E) (Y : (V → B) → Prop) (o : B)
    (x : X) (y : V → B) (e : E) := Y y → e ∈ row x ∧ Disjoint (G.ends e) (Hits o y)

omit [Nonempty B] in
lemma State.safe {P : Law X} {Q : Law (V → B)}
    (h : State G row Y o p r t k P Q) (hr : 1 < 8*r) : Safe (Task G row Y o) P Q := by
  obtain ⟨hy,C,D,J,_,_,hcov,hcap,_,hJ,_⟩ := h
  obtain ⟨y,hq⟩ := Q.some_atom
  have hh := hy y hq
  intro e he
  by_cases hc : e ∈ C
  · obtain ⟨x,hx⟩ := P.some_atom
    exact hcov e hc ((he x y hx hq hh).2.mono_right (hJ y hq))
  · have hm := mass_subset (P := fun _ => True) (Q := fun x => ({e} : Finset E) ⊆ Frag.rest row C x)
      P.nn (fun x hx _ => singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(he x y hx hq hh).1,hc⟩))
    have hb := hm.trans (cap_mass hcap _)
    rw [P.all,card_singleton,pow_one] at hb
    exact not_lt.mpr hb (inv_lt_one_of_one_lt₀ hr)

/-- The input rows and legal columns need not exhaust their ambient types. -/
structure Inputs (G : Graph V E) (row : X → Finset E) (π : Law X)
    (o : B) (R R₂ r p q q' β z δ : ℝ) (m t k : ℕ) : Prop where
  matching : ∀ i, DisjointEdges G (row i)
  cap : Cap R π.wt row
  edges : Fintype.card E ≤ m
  ratio : 8*r ≤ R*(1/2)
  large : 1 < 8*r
  p0 : 0 < p
  p1 : p ≤ 1/2
  q0 : 0 < q
  q1 : q ≤ 1
  qcost : q*(8*r) ≤ 1
  rates : Mixed.Rates k r (r/t) β (1/128)
  rounds : (Frag.rounds k:ℝ)*β ≤ p
  residual : 0 < R₂
  q'0 : 0 < q'
  q'1 : q' < 1
  q't : q'*t ≤ p
  q'r : 25*q'*(8*r) ≤ p
  hit : (Frag.rounds m:ℝ)*2^24 ≤ q'*R₂
  supply : ColumnInput V B o p z
  initial : ∀ (U : (V → B) → Prop) (h : 49/100 ≤ mass (Law.uniform (V → B)).wt U),
    Admits ((Law.uniform (V → B)).cut (lt_of_lt_of_le (by norm_num) h)) o ∅ ∅ p
  rows : ∀ S f, mass π.wt (exceptional row π.wt f S q R₂ (t^2) k) ≤ δ
  cols : ∀ S g, ∃ F, mass (Law.uniform (V → B)).wt F ≤ δ ∧
    ∀ y, S y → ¬ F y → ∀ C : Finset V, C.card ≤ 2*k → Certificate S g z t C y

variable {π : Law X}
theorem Inputs.prepare (a : Inputs G row π o R R₂ r p q q' β z δ m t k) (Y : (V → B) → Prop) :
    Preparation (Task G row Y o) π.wt (Law.uniform (V → B)).wt δ (State G row Y o p r t k) := by
  refine ⟨π.nn,(Law.uniform _).nn,fun _ _ h => State.safe h a.large,?_⟩
  intro U V' f g
  let S x := ¬ U x
  let T y := Y y ∧ ¬ V' y
  obtain ⟨F,hF,hcert⟩ := a.cols T g
  refine ⟨_,F,a.rows S f,hF,?_⟩
  intro P Q state hU hV he hf half
  obtain ⟨hY,C,D,J,hc,hd,hcov,hcap,hdis,hJ,had⟩ := state
  obtain ⟨U',T',hu,ht,hbox⟩ := half
  let P' := P.cut (show 0 < mass P.wt U' from lt_of_lt_of_le (by norm_num) hu)
  have hc' : Cap (4*r) P'.wt (Frag.rest row C) := by
    have hh := cap_restrict hcap (by linarith [a.large]) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) hu
    rwa [show 8*r*(1/2) = 4*r by ring] at hh
  have hr (x) (hx : 0 < P'.wt x) := restrict_pos P.nn hx
  have hp := propose P' a.matching hd hcov (fun x hx => hdis x (hr x hx).1) hc'
    (S := S) (f := f) (μ := π.wt) (R := R₂) (fun x hx => ⟨hU _ (hr x hx).1,he _ (hr x hx).1⟩)
    a.q0 a.q1 a.qcost a.rates a.rounds (by linarith [a.p1])
  obtain ⟨P₁,Q₁,C₁,D₁,J₁,hP,hQ,hb,hs⟩ := restore a.edges π.nn P' Q g o T T'
    a.p0 a.p1 a.q'0 a.q'1 a.residual (by linarith [a.large]) a.q't a.q'r a.hit a.supply
    ht had (fun y hy _ => hcert y ⟨hY y hy,hV y hy⟩ (hf y hy))
    (fun x y hx hy => hbox x y (hr x hx).1 hy (hr x hx).2) hp
  exact ⟨P₁,Q₁,⟨fun y hy => (hQ y hy).1,C₁,D₁,J₁,hs⟩,hP,fun y hy => (hQ y hy).2,hb⟩

theorem finite_matching (a : Inputs G row π o R R₂ r p q q' β z δ m t k)
    (hy : 1/2 ≤ mass (Law.uniform (V → B)).wt Y)
    (D : DAG X {y // Y y} E L (Outside G row o Y)) :
    1/100 < (Fintype.card L:ℝ)*δ := by
  let ν := Law.uniform (V → B)
  obtain ⟨y₀,_,h₀⟩ := mass_pos ((by norm_num : (0:ℝ) < 1/2).trans_le hy)
  let embed (y : V → B) : {y // Y y} := if h : Y y then ⟨y,h⟩ else ⟨y₀,h₀⟩
  have he : Nonempty (DAG X (V → B) E L (Task G row Y o)) := by
    refine ⟨⟨D.row,fun i y => D.col i (embed y),D.root,D.height,
      fun x y => D.full x (embed y),?_⟩⟩
    intro i
    rcases D.step i with ⟨e,he⟩|⟨j,l,hj,hl,hc⟩
    · left
      refine ⟨e,fun x y h hy => ?_⟩
      have hh := he x (embed y) h
      simpa only [Outside,embed,dif_pos hy] using hh
    · exact Or.inr ⟨j,l,hj,hl,fun x y => hc x (embed y)⟩
  obtain ⟨D'⟩ := he
  by_contra! h
  apply (a.prepare Y).no_dag D'
  intro U F hu hf
  let S x := ¬ U x
  let T y := Y y ∧ ¬ F y
  have hs : 1/2 ≤ mass π.wt S := by
    unfold S
    rw [mass_neg,π.total]
    linarith
  have ht : 49/100 ≤ mass ν.wt T := by
    have hh := (mass_subset (P := Y) (Q := fun y => T y ∨ F y)
      ν.nn (fun y _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩)).trans
        (mass_or ν.nn T F)
    change mass ν.wt F ≤ _ at hf
    change 1/2 ≤ mass ν.wt Y at hy
    linarith
  let P := π.cut (show 0 < mass π.wt S from lt_of_lt_of_le (by norm_num) hs)
  let Q := ν.cut (show 0 < mass ν.wt T from lt_of_lt_of_le (by norm_num) ht)
  have hc : Cap (8*r) P.wt (Frag.rest row ∅) := by
    have hh := cap_restrict a.cap (by linarith [a.ratio,a.large])
      (by norm_num : (0:ℝ) < 1/2) (by norm_num) hs
    exact (cap_mono hh (by linarith [a.large]) a.ratio).shrink
      (fun _ _ => sdiff_subset)
  refine ⟨P,Q,⟨fun _ h => (restrict_pos ν.nn h).2.1,∅,∅,∅,by simp,by simp,by simp [Covered],
    hc,?_,fun _ _ => empty_subset _,a.initial _ ht⟩,
    fun _ h => (restrict_pos π.nn h).2,fun _ h => (restrict_pos ν.nn h).2.2⟩
  intro x _
  refine disjoint_left.mpr fun e _ he => ?_
  have h0 := subset_empty.mp (mem_filter.mp he).2
  have h2 := G.pair e
  simp [h0] at h2

end Comparison.Matching
