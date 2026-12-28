import FragAvoid

/-! A common quantitative row-preparation theorem for Sections 7 and 9.
A mask off T is represented by deleting T from a full product sample.
The group distribution is the original law conditioned on the group,
so this also proves the uniform version when the original law is uniform. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {μ f : X → ℝ}
  {row : X → Finset V} {q R A B t : ℝ} {N L k l u b : ℕ} {S G : X → Prop}
  {I T : Finset V}

def exceptional (row : X → Finset V) (μ f : X → ℝ) (S : X → Prop) (q A : ℝ)
    (b k : ℕ) (x : X) :=
  S x ∧ ∃ T : Finset V, T.card ≤ b ∧
    1/10 < fail q (fun W => Win μ row f S x T A k (row x ∪ (W \ T)))

omit [Fintype V] in
lemma win_from_tag (hn : ∀ i, 0 ≤ μ i) {x y : X} {W : Finset V}
    (hi : I ⊆ row x) (hd : Disjoint W T) (hy : 0 < restrict μ G y)
    (hf : f y ≤ f x) (hs : rest row I y \ W ⊆ rest row I x)
    (hl : (rest row I y \ W).card ≤ L) (hr : ¬ remainder μ row f S G x I T A k L y) :
    Win μ row f S x T A k (row x ∪ W) := by
  have he : rest row I y ∩ T ⊆ rest row I y \ W := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨h1, fun hw => disjoint_left.mp hd hw h2⟩
  have hw : Win μ row f S x T A k (row y) := by
    by_contra hbad
    exact hr ⟨_,(card_le_card he).trans hl,(restrict_pos hn hy).2,hf,rfl,hbad⟩
  refine win_mono hw ?_
  intro v hv
  by_cases hh : v ∈ W
  · exact mem_union.mpr (Or.inr hh)
  by_cases hI : v ∈ I
  · exact mem_union.mpr (Or.inl (hi hI))
  have hre : v ∈ rest row I y := mem_sdiff.mpr ⟨hv,hI⟩
  exact mem_union.mpr (Or.inl (mem_sdiff.mp (hs (mem_sdiff.mpr ⟨hre,hh⟩))).1)

lemma contradiction_rows (hn : ∀ i, 0 ≤ μ i) (hg : Group μ row B G I)
    (hs : ∀ i, G i → exceptional row μ f S q A b k i)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) (hA : 0 < A) (hab : A ≤ B)
    (hq : (rounds N : ℝ) * 2^24 ≤ q*B) (hq1 : q ≤ 1)
    (hk : Budget B A (cut N (22*L)) l)
    (hsize : I.card + L + l ≤ k)
    (herr : (rounds N + 1 : ℝ)*tiny L + cut N (2*L) + cut N (13*L) < (1-q)^b / 10) :
    False := by
  have hB := hA.trans_le hab
  have hp : 0 < q := pos_of_mul_pos_left (lt_of_lt_of_le
    (by unfold rounds; positivity) hq) hB.le
  let π := restrict μ G
  have hπ : ∀ i, 0 ≤ π i := restrict_nn hn G
  have hm : ∑ i, π i = 1 := restrict_sum hg.pos
  have hT (x : X) : ∃ T : Finset V, G x → T.card ≤ b ∧
      1/10 < fail q (fun W => Win μ row f S x T A k (row x ∪ (W \ T))) := by
    by_cases h : G x
    · obtain ⟨T,ht⟩ := (hs x h).2
      exact ⟨T, fun _ => ht⟩
    · exact ⟨∅,fun hx => (h hx).elim⟩
  choose T ht using hT
  let D (x : X) := remainder μ row f S G x I (T x) A k L
  have hd (x : X) : mass π (D x) ≤ cut N (20*L) :=
    remainder_bound hn hg (fun i hi => (hs i hi).1) hA hab hN hnv hk hsize x (T x)
  obtain ⟨K,hK,_⟩ := ordered_tags_full hg.cap hm hN hnv hB hq hq1 f L
  have he := independent_bad hK hπ hm hN hnv hp.le hq1 D hd
  refine (not_le_of_gt herr) (le_trans ?_ he)
  calc
    _ = ∑ x, π x * ((1-q)^b / 10) := by rw [← sum_mul,hm,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      rcases (hπ x).eq_or_lt with h0|hx
      · change π x * _ ≤ π x * _
        rw [← h0, zero_mul, zero_mul]
      have hG := (restrict_pos hn hx).2
      obtain ⟨htx,hfail⟩ := ht x hG
      apply mul_le_mul_of_nonneg_left _ hx.le
      let P (W : Finset V) := Win μ row f S x (T x) A k (row x ∪ W)
      have hlo : (1-q)^b / 10 ≤ mass (ber q) (fun W => Disjoint W (T x) ∧ ¬ P W) := by
        rw [← avoid_fail hp (T x) P, div_eq_mul_one_div]
        exact mul_le_mul (pow_le_pow_of_le_one (sub_nonneg.mpr hq1)
          (sub_le_self _ hp.le) htx) hfail.le (by norm_num)
          (pow_nonneg (sub_nonneg.mpr hq1) _)
      refine hlo.trans (mass_subset (ber_nn hp.le hq1) ?_)
      rintro W _ ⟨hw,hnw⟩
      by_cases h : Dense (rest row I) f K N L W x
      · right
        by_contra hf
        obtain ⟨y,hy,hfy,hsy,hly,hdy⟩ := dense_witness hK h hf
        exact hnw (win_from_tag hn (hg.common x hG) hw hy hfy hsy hly hdy)
      · exact Or.inl h

/-- Finite form of both the index and matching row lemmas. R is the
original spread, B the intermediate spread, A the final spread. u and l
bound additional common pointers in the two maximizations. The arbitrary
forbidden set has size at most b, and t is the exceptional mass. -/
theorem prepare_rows (hc : Cap R μ row) (S : X → Prop) (f : X → ℝ)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) (hA : 0 < A) (hab : A ≤ B) (hbr : B ≤ R)
    (hq : (rounds N : ℝ) * 2^24 ≤ q*B) (hq1 : q ≤ 1) (ht : 0 < t)
    (hu : Budget R B t u) (hl : Budget B A (cut N (22*L)) l) (hk : u + L + l ≤ k)
    (herr : (rounds N + 1 : ℝ)*tiny L + cut N (2*L) + cut N (13*L) < (1-q)^b / 10) :
    mass μ (exceptional row μ f S q A b k) ≤ t := by
  by_contra! hbig
  have hB := hA.trans_le hab
  obtain ⟨G,I,hg,hs,hlo⟩ := maximize hc.nn (ht.trans hbig) hB row
  have hi := group_size hc hg (hbig.le.trans hlo) hB hbr ht hu
  exact contradiction_rows hc.nn hg hs hN hnv hA hab hq hq1 hl (by omega) herr

end Frag
