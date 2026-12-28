import FragBranchCost

/-! Adaptive partitioning. The potential at a node with word mass x and
J forbidden parts is ε d^J √x. It pays for all label branches together.
The other branch reduces the set of available words strictly. -/
noncomputable section
namespace Frag
open Comparison Finset
open Sparse (ref)
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {D W : Finset V} {M H : Finset (Finset V)} {p d ε C r : ℝ}

namespace Task
variable {A : Task V B} {R Y : Finset (V → B)}

structure Settings (A : Task V B) (p d ε : ℝ) : Prop where
  hp : 0 < p
  hp1 : p ≤ 1
  he : 0 ≤ ε
  hd : 0 ≤ d
  ha : 0 < A.a
  hk : 0 < A.k
  split : ∀ j : ℕ, A.k ≤ j → 2*((1-p+p*(Fintype.card B:ℝ))^(A.u*j) * d^j) ≤ Real.sqrt (A.a^j)
  discard : ∀ M, MatchingOff A.u A.T M → A.k ≤ M.card → A.t < A.u*M.card → ∀ w : V → B,
    mass A.P.wt (Avoids M w) ≤ (ε*d^M.card)^2

omit [DecidableEq B] [Nonempty B] in
lemma single_cost (g : A.Settings p d ε) (h : A.Path R D W M)
    (hj : M = ∅ ∨ A.k ≤ M.card) (ht : A.t < (places M).card) :
    amount A.P R ≤ A.target ε d M R := by
  have he := g.he
  have hd := g.hd
  have hk : A.k ≤ M.card := hj.resolve_left (by rintro rfl; simp [places] at ht)
  obtain ⟨w,hw⟩ := h.skip
  have hh : amount A.P R ≤ (ε*d^M.card)^2 := by
    rw [amount_mass]
    exact (mass_subset A.P.nn (fun y _ hy => hw _ hy)).trans
      (g.discard M h.ok hk (ht.trans_le (places_card h.ok)) w)
  have he' : Real.sqrt (amount A.P R) ≤ ε*d^M.card := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε*d^M.card)] using Real.sqrt_le_sqrt hh
  exact le_trans (le_of_eq (Real.mul_self_sqrt (amount_nn A.P R)).symm)
    (mul_le_mul_of_nonneg_right he' (Real.sqrt_nonneg _))

lemma pay (g : A.Settings p d ε) (h : A.Path R D W M) (hY : Y ⊆ R)
    (hh : MatchingOff A.u (A.T ∪ places M) H) (hk : A.k ≤ H.card)
    (hb : A.a^H.card * amount A.P R < amount A.P Y) :
    (1-p+p*(Fintype.card B:ℝ))^(A.u*H.card) * A.target ε d (M ∪ H) Y +
      A.target ε d M (R \ Y) ≤ A.target ε d M R := by
  have hd := g.hd
  have he := g.he
  have hp := g.hp
  have hp1 := sub_nonneg.mpr g.hp1
  have ha := g.ha
  have hroot := Real.sqrt_le_sqrt hb.le
  rw [Real.sqrt_mul (by positivity)] at hroot
  have hcost := root_split (by positivity : 0 ≤ (1-p+p*(Fintype.card B:ℝ))^(A.u*H.card)*d^H.card)
    (amount_nn A.P R) (amount_nn A.P Y) (amount_le _ hY)
    ((mul_le_mul_of_nonneg_right (g.split _ hk) (Real.sqrt_nonneg _)).trans hroot)
  have hpaid := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ ε * d^M.card)
  have hh' : amount A.P (R \ Y) = amount A.P R - amount A.P Y := by
    unfold amount
    exact eq_sub_of_add_eq (sum_sdiff hY)
  unfold target
  rw [hh',card_union_of_disjoint (match_grow h.ok hh).1.symm,pow_add]
  linarith only [hpaid]

lemma all_paths (g : A.Settings p d ε) (n : ℕ) (h : A.Path R D W M)
    (hj : M = ∅ ∨ A.k ≤ M.card) (hn : rank R M < n) :
    A.Refined ε d p R D W M := by
  induction n generalizing R D W M with
  | zero => omega
  | succ n ih =>
    have hd := g.hd
    have he := g.he
    have hp := g.hp
    have h1 := g.hp1
    have ht : 0 ≤ A.target ε d M R := by unfold target; positivity
    have easy (h : ∀ U ⊆ D, A.loss R (W ∪ U) ≤ A.target ε d M R) : A.Refined ε d p R D W M :=
      le_trans (ref_mono hp.le h1 (g := fun _ => A.target ε d M R) h) (ref_const _ _ _).le
    by_cases hr : 0 < mass A.P.wt (· ∈ R)
    · by_cases hs : (places M).card ≤ A.t
      · by_cases hw : Weak A.u A.k A.a (given A.P (· ∈ R) hr) (A.T ∪ places M)
        · exact easy fun U hu => (terminal h hr hs hw hu).trans ht
        obtain ⟨H,hh,hk,w,hb⟩ := violation A hr hw
        let Y := branch R H w
        have hY : Y ⊆ R := filter_subset _ _
        have hy : 0 < amount A.P Y :=
          lt_of_le_of_lt (mul_nonneg (pow_nonneg g.ha.le _) (amount_nn _ _)) hb
        have hy' : Y.Nonempty := nonempty_iff_ne_empty.mpr
          (by intro h; simp [h,amount] at hy)
        have hsm : rank (R \ Y) M < rank R M := by
          have hc := card_le_card hY
          have hh := card_pos.mpr hy'
          unfold rank
          rw [card_sdiff hY]
          omega
        have hrest := ih (h.mono (sdiff_subset : R \ Y ⊆ R)) hj (by omega)
        have hmarked := branch_cost h hp h1 he hd hh (g.hk.trans_le hk) w (by
          intro R' D' W' hn' h'
          have hh : A.k ≤ (M ∪ H).card := hk.trans (card_le_card subset_union_right)
          exact ih h' (Or.inr hh) (by omega))
        refine le_trans (b := taskMean A p Y D W + taskMean A p (R \ Y) D W) ?_
          ((add_le_add hmarked hrest).trans (pay g h hY hh hk hb))
        unfold taskMean
        rw [← ref_add]
        exact ref_mono hp.le h1 fun U _ => A.loss_split hY _
      · exact easy fun U _ => (A.loss_le _ _).trans (single_cost g h hj (lt_of_not_ge hs))
    · exact easy fun U _ => (A.loss_le _ _).trans
        ((amount_mass _ _).le.trans ((le_of_not_gt hr).trans ht))

end Task

lemma partition_of_settings {A : Task V B} (g : A.Settings p d ε) (D : Finset V) :
    Partitioned A.u A.k A.t A.a p ε A.P A.T D := by
  let G (U : Finset V) := A.best univ (U ∩ D)
  choose part hpart using (fun U : Finset V => (A.optimal univ (U ∩ D)).2)
  refine ⟨fun U y => y ∈ G U,part,hpart,?_⟩
  have hh : A.Path univ D ∅ ∅ := by
    refine ⟨by constructor <;> simp,by simp [places],by simp,?_⟩
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨fun _ => b, by simp [Avoids]⟩
  have he := Task.all_paths g _ hh (Or.inl rfl) (Nat.lt_succ_self _)
  have hu : amount A.P univ = 1 := A.P.total
  unfold Task.Refined taskMean Sparse.ref Task.loss Task.target at he
  simp only [hu, empty_union,card_empty,pow_zero,mul_one,Real.sqrt_one,
    mul_sub,sum_sub_distrib,ber_sum, amount_mass] at he
  change _ ≤ ∑ U, ber p U * mass A.P.wt (· ∈ A.best univ (U ∩ D))
  linarith

/-- Finite adaptive partition theorem. The two numerical tests respectively
pay for the new labels, and make every path with too many marked positions
negligible. The latter is only tested at j ≥ k. -/
theorem adaptivepartition {P Q : Law (V → B)} {T : Finset V} {u k t : ℕ} {a : ℝ}
    (h : Mask r P T) (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ C)
    (hQ : ∀ y, Q.wt y ≤ C * P.wt y) (D : Finset V)
    (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ ε) (hd : 0 ≤ d) (ha : 0 < a) (hk : 0 < k)
    (hcost : ∀ j : ℕ, k ≤ j → 2*((1-p+p*(Fintype.card B:ℝ))^(u*j) * d^j) ≤ Real.sqrt (a^j))
    (hcut : ∀ j : ℕ, k ≤ j → t < u*j →
      (2*C) * (1-(r/Fintype.card B)^u)^j ≤ (ε*d^j)^2) :
    Partitioned u k t a p ε Q T D := by
  let A : Task V B := ⟨Q,T,u,k,t,a⟩
  refine partition_of_settings (A := A) (d := d) ⟨hp,hp1,he,hd,ha,hk,hcost,?_⟩ D
  intro M hm hj ht w
  exact (mask_matching h hr hr1 hc hQ hm w).trans (hcut _ hj ht)

end Frag
