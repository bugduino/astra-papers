import FragProtect

/-! Avoidance of old restrictions and the averaged second-tag mass
in a remainder depending on an independently drawn row. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {π f : X → ℝ}
  {row : X → Finset V} {K : Finset V → X × X → ℝ} {q c : ℝ} {N L : ℕ}

lemma avoid_weight (hq : 0 < q) (T : Finset V) (g : Finset V → ℝ) :
    (1-q)^T.card * (∑ W, ber q W * g (W \ T)) =
    ∑ W : Finset V, if Disjoint W T then ber q W * g W else 0 := by
  have he (W : Finset V) : (W ∪ T) \ T = W \ T := by
    ext v
    simp
    tauto
  have h := plant hq T (fun U => g (U \ T))
  simp only [he] at h
  rw [h, mul_sum, ← sum_filter]
  let S := univ.filter (fun U : Finset V => T ⊆ U)
  calc
    _ = ∑ U ∈ S, (1-q)^T.card * (ber q U * ((q^T.card)⁻¹ * g (U \ T))) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun U _ => ?_
      by_cases h : T ⊆ U <;> simp [like,h]
    _ = _ := by
      refine sum_bij' (fun U _ => U \ T) (fun W _ => W ∪ T) ?_ ?_ ?_ ?_ ?_
      · exact fun U _ => mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2⟩
      · exact fun W _ => mem_filter.mpr ⟨mem_univ _,subset_union_right⟩
      · exact fun U hU => sdiff_union_of_subset (mem_filter.mp hU).2
      · intro W hW
        change (W ∪ T) \ T = W
        rw [he]
        exact sdiff_eq_self_of_disjoint (mem_filter.mp hW).2
      · intro U hU
        have htu := card_le_card (mem_filter.mp hU).2
        have hu := card_le_univ U
        dsimp
        unfold ber
        rw [card_sdiff (mem_filter.mp hU).2, show q^U.card = q^(U.card-T.card)*q^T.card by
          rw [← pow_add,Nat.sub_add_cancel htu], show Fintype.card V - (U.card - T.card) =
            T.card + (Fintype.card V - U.card) by omega, pow_add]
        field_simp
        ring

lemma avoid_fail (hq : 0 < q) (T : Finset V) (P : Finset V → Prop) :
    (1-q)^T.card * fail q (fun W => P (W \ T)) =
    mass (ber q) (fun W => Disjoint W T ∧ ¬ P W) := by
  have hh := avoid_weight hq T (ind (fun W => ¬ P W))
  rw [fail_mass, mass_ind]
  refine hh.trans ?_
  refine sum_congr rfl fun W _ => ?_
  by_cases hd : Disjoint W T <;> by_cases hp : P W <;> simp [ind,hd,hp]

def flooded (K : Finset V → X × X → ℝ) (N L : ℕ) (D : X → Prop) (W : Finset V) :=
  cut N (4*L) ≤ mass (K W) (fun a => D a.2)

lemma flooded_bound (h : Tags row π f L q ((N:ℝ)^(3*L)) c K)
    (hN : 2 ≤ N) (hq : 0 ≤ q) (hq1 : q ≤ 1) {D : X → Prop} (hd : mass π D ≤ cut N (20*L)) :
    mass (ber q) (flooded K N L D) ≤ cut N (13*L) := by
  have he := mass_markov (P := flooded K N L D) (ber_nn hq hq1)
    (f := fun W => mass (K W) (fun a => D a.2)) (fun W => mass_nn (h.nn _) _)
    (t := cut N (4*L)) (fun _ _ h => h)
  have he' := (he.trans (h.snd_event D)).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [show 20*L = 3*L+17*L by omega, cut_reduce hN] at he'
  apply le_of_mul_le_mul_left _ (cut_pos hN (4*L))
  rw [show cut N (4*L) * cut N (13*L) = cut N (17*L) by
    rw [show 17*L=4*L+13*L by omega]; simp [cut,pow_add,mul_comm]]
  exact he'

lemma dense_witness (h : Tags row π f L q ((N:ℝ)^(3*L)) c K)
    {D : X → Prop} {W : Finset V} {x : X} (hd : Dense row f K N L W x)
    (hf : ¬ flooded K N L D W) :
    ∃ y, 0 < π y ∧ f y ≤ f x ∧ row y \ W ⊆ row x ∧ (row y \ W).card ≤ L ∧ ¬ D y := by
  obtain ⟨F,hF,hs,hm⟩ := hd
  by_contra! hbad
  apply hf
  refine hm.trans (mass_subset (h.nn W) ?_)
  intro a ha hak
  have he : row a.2 \ W = F := hak.1
  exact hbad a.2 (h.good W _ ha).right hak.2 (he ▸ hF) (he ▸ hs)

omit [DecidableEq V] in
lemma exchange_event (q : ℝ) (π : X → ℝ) (P : X → Finset V → Prop) :
    (∑ x, π x * mass (ber q) (P x)) = ∑ W, ber q W * mass π (fun x => P x W) := by
  simp only [mass,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun W _ => sum_congr rfl fun x _ => by
    by_cases h : P x W <;> simp [h,mul_comm]

/-- The order test and the remainder test are performed against an
independent row x. In particular we never condition the second marginal
on its first tag. -/
lemma independent_bad (h : Tags row π f L q ((N:ℝ)^(3*L)) c K)
    (hn : ∀ i, 0 ≤ π i) (hm : ∑ i, π i = 1)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (D : X → X → Prop) (hd : ∀ x, mass π (D x) ≤ cut N (20*L)) :
    (∑ x, π x * mass (ber q) (fun W => ¬ Dense row f K N L W x ∨ flooded K N L (D x) W))
      ≤ c + cut N (2*L) + cut N (13*L) := by
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (mass_or (ber_nn hq hq1) (fun W => ¬ Dense row f K N L W x)
      (flooded K N L (D x))) (hn x)) ?_
  simp only [mul_add,sum_add_distrib]
  rw [exchange_event q π (fun x W => ¬ Dense row f K N L W x)]
  refine add_le_add (h.dense_mean hm hN hnv hq hq1) ?_
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (flooded_bound h hN hq hq1 (hd x)) (hn x)) ?_
  rw [← sum_mul,hm,one_mul]

end Frag
