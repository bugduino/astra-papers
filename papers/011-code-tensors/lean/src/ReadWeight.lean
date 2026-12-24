import Codes
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}
  (C : HalfCode R A r) {I S U V : Finset R}

def wtRead (u : R → A → ℝ) (I : Finset R) (S : Finset R) (y : S → A) : ℝ :=
  ∑ w : ↥C.words, if C.read S w = y then ∏ i ∈ I, u i (w.val i) else 0

theorem wt_exact (u : R → A → ℝ) (dis : Disjoint S I)
    (size : S.card + I.card = r) (y : S → A) :
    C.wtRead u I S y = ∏ i ∈ I, ∑ a, u i a := by
  let e := Equiv.ofBijective _ (C.two_blocks dis size)
  let f := fun z : (S → A) × (I → A) =>
    if z.1 = y then ∏ i : I, u i (z.2 i) else 0
  have E : C.wtRead u I S y = ∑ w, f (e w) := by
    unfold wtRead
    apply sum_congr rfl
    intro w _
    rw [← prod_attach I]
    rfl
  rw [E,Equiv.sum_comp,Fintype.sum_prod_type_right,← prod_attach I, show I.attach = univ by ext; simp,
    Fintype.prod_sum (κ := fun _ : ↥I => A) (fun i a => u i.val a)]
  simp [f]

theorem wt_small (u : R → A → ℝ) (dis : Disjoint S I)
    (size : S.card + I.card ≤ r) (y : S → A) :
    C.wtRead u I S y = (∏ i ∈ I, ∑ a, u i a) * (Fintype.card A : ℝ)^(r-S.card-I.card) := by
  obtain ⟨T,hd,ht⟩ := C.extra_exists (S ∪ I) (by rwa [card_union_of_disjoint dis])
  rw [card_union_of_disjoint dis] at ht
  obtain ⟨st,it⟩ := disjoint_union_left.mp hd
  let v : R → A → ℝ := fun i a => if i ∈ I then u i a else 1
  have E := C.wt_exact v (disjoint_union_right.mpr ⟨dis,st⟩)
    (by rw [card_union_of_disjoint it]; omega) y
  have eq : C.wtRead u I S y = C.wtRead v (I ∪ T) S y := by
    apply sum_congr rfl
    intro w _
    rw [prod_union it, prod_eq_one (s := T) (fun i hi => by simp [v,disjoint_right.mp it hi]),mul_one]
    congr 1
    exact prod_congr rfl fun i hi => by simp [v,hi]
  rw [eq,E,prod_union it,show r-S.card-I.card = T.card by omega]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [v,hi]
  · rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [v,disjoint_right.mp it hi]

theorem wt_total (u : R → A → ℝ) (size : I.card ≤ r) :
    (∑ w : ↥C.words, ∏ i ∈ I, u i (w.val i)) =
    (∏ i ∈ I, ∑ a, u i a) * (Fintype.card A : ℝ)^(r-I.card) := by
  let y : (↥(∅ : Finset R) → A) := fun i => (Finset.not_mem_empty i.val i.property).elim
  have E := C.wt_small u (show Disjoint ∅ I by simp) (by simpa using size) y
  have k (w : ↥C.words) : C.read ∅ w = y := Subsingleton.elim _ _
  simpa only [wtRead,k,if_true,card_empty,Nat.sub_zero] using E

end Candidate.HalfCode
