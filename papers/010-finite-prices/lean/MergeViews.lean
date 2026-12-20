import BankWalk
import LabelBins
import Routing10
namespace Astra.Moment
noncomputable section
open Classical Finset Module Submodule Finite
variable {I J L Z : Type} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype J] [Fintype Z]
    {d R m t h q u e : ℕ}

def Wide (p : Z → J → I) (R h : ℕ) [Fintype I] :=
  ∀ U : Space I, Apart U h → R ≤ finrank ℝ U →
    ∃ W : Space I, W ≤ U ∧ finrank ℝ W = R ∧
      Fintype.card Z * R ≤ 64*∑ i, finrank ℝ (W.map (readList (p i)))

lemma dimension {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (V : Z → Submodule ℝ E) (S : Finset Z) :
    finrank ℝ ↥(S.sup V) ≤ ∑ j ∈ S, finrank ℝ (V j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sup_insert,sum_insert h]
    have := finrank_sup_add_finrank_inf_eq (V a) (s.sup V)
    omega

lemma packed (p : Z → J → Fin m) (y : Fin m → Fin d → L)
    (r : Z → L) (le : Fintype.card Z ≤ 2*Fintype.card L)
    (inc : ∀ i j, ∃ z, r z = y i j ∧ i ∈ Set.range (p z))
    (ht : 0 < t) (fit : t*R < h) (sam : sampled y R t) : Wide p R h := by
  intro U far large
  obtain ⟨W,hw,dim⟩ := exact_dim U large
  let S (l) := univ.filter (fun z => r z = l)
  let V (l) := (S l).sup fun z => view W (p z)
  have covers (i j) : coord W i ∈ V (y i j) := by
    obtain ⟨z,hz,mem⟩ := inc i j
    have inS : z ∈ S (y i j) := mem_filter.mpr ⟨mem_univ _,hz⟩
    exact (le_sup (f:=fun a => view W (p a)) inS) (in_view W mem)
  have lo := wide_of_samples y V covers (fun x hx => far x (hw hx)) dim ht fit sam
  have hi : ∑ l, finrank ℝ (V l) ≤ ∑ z, finrank ℝ (W.map (readList (p z))) := by
    refine (sum_le_sum (s:=univ) (fun l _ => dimension (fun z => view W (p z)) (S l))).trans ?_
    unfold S
    simp only [sum_filter,view_dim]
    rw [sum_comm]
    simp
  refine ⟨W,hw,dim,?_⟩
  have he := Nat.mul_le_mul_right R le
  rw [mul_assoc] at he
  omega

lemma split_labels (y : Fin m → Fin d → L) (hu : 0 < u)
    (room : Fintype.card L + m*d/u ≤ q) :
    ∃ (z : Fin m → Fin d → Fin q) (r : Fin q → L), (∀ i j, r (z i j) = y i j) ∧
      ∀ a, (regions z a).card ≤ u := by
  obtain ⟨f,eq,sz⟩ := label_bins hu (Function.uncurry y) (q:=q) (by simpa using room)
  let r (a : Fin q) := if h : ∃ v, f v = a then Function.uncurry y h.choose else Classical.arbitrary L
  let z := Function.curry f
  refine ⟨z,r,?_,?_⟩
  · intro i j
    have hh : ∃ v, f v = z i j := ⟨(i,j),rfl⟩
    unfold r; rw [dif_pos hh]; exact eq _ (i,j) hh.choose_spec
  · intro a
    refine le_trans ?_ (sz a)
    let T := univ.filter fun v => f v = a
    refine (card_le_card (show regions z a ⊆ T.image Prod.fst from ?_)).trans card_image_le
    intro i hi
    simp only [regions,mem_filter,mem_univ,true_and] at hi
    obtain ⟨j,hj⟩ := hi
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

#print axioms packed
end
end Astra.Moment
