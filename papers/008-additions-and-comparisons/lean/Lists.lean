import Sampling
import Balance
import Incidence
namespace Astra
noncomputable section
open Classical Finset Module
variable {J L I K X : Type} [Fintype J] [Fintype L] [Fintype I] [Fintype K] [Fintype X]

lemma avoid_two [Nonempty J] (e : J ≃ L) (A : Finset J) (B : Finset L)
    (ha : 4*A.card ≤ Fintype.card J) (hb : 4*B.card ≤ Fintype.card L) :
    ∃ a : J, a ∉ A ∧ e a ∉ B := by
  by_contra! h
  have he : univ ⊆ A ∪ B.image e.symm := by
    intro x _
    by_cases hx : x ∈ A
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_image.mpr ⟨e x,h x hx,e.symm_apply_apply _⟩)
  have hc := (card_le_card he).trans (card_union_le _ _)
  rw [card_univ,card_image_of_injective _ e.symm.injective] at hc
  rw [← Fintype.card_congr e] at hb
  have hp := Fintype.card_pos (α:=J)
  omega

lemma frequency {y : J → X} {A : Finset X} {group : I → J} {w : ℕ}
    (hw : ∀ j, (univ.filter fun i => group i = j).card ≤ w) :
    visits A (y ∘ group) ≤ visits A y * w := by
  let B := univ.filter fun j => y j ∈ A
  let F := fun j => univ.filter fun i => group i = j
  have hs : (univ.filter fun i => y (group i) ∈ A) ⊆ B.biUnion F := by
    intro i hi
    exact mem_biUnion.mpr ⟨group i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (by simpa only [smul_eq_mul] using sum_le_card_nsmul B (fun j => (F j).card) w (fun j _ => hw j)))

variable {d k R h δ w c : ℕ}

lemma sample_lift [Nonempty L] (K : Type) [Fintype K] (hd : 0 < d)
    (group : I → J) (hw : ∀ j, (univ.filter fun i => group i = j).card ≤ w)
    (ht : 2*h*w ≤ δ) (hp : 0 < w)
    (hr : 2*Fintype.card (J × K)*R ≤ h*2^d)
    (y : J → Fin d → L) (hy : ¬ Miss (markPoly R) K h y) :
    Samples (y ∘ group) R k δ := by
  intro U hu W _ H _ hc
  let A := univ.filter (Marked W H (d:=d))
  have ha : A ∈ polyClass (markPoly R (L:=L) (d:=d)) := by
    obtain ⟨z,hz⟩ := mark_code hd (by rw [Subspace.dual_finrank_eq,hu]) W H
    exact mem_filter.mpr ⟨mem_univ _,z,by simp [A,hz]⟩
  rw [count_marked] at hc
  have hf : 2^d * A.card ≤ Fintype.card (Fin d → L) * R := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact_mod_cast hc
  have hs : 2 * (Fintype.card (J × K) * A.card) ≤ h * Fintype.card (Fin d → L) := by
    apply le_of_mul_le_mul_right _ (show (0:ℕ) < 2^d by positivity)
    calc
      _ = 2*Fintype.card (J × K) * (2^d*A.card) := by ring
      _ ≤ 2*Fintype.card (J × K) * (Fintype.card (Fin d → L)*R) := Nat.mul_le_mul_left _ hf
      _ = (2*Fintype.card (J × K)*R)*Fintype.card (Fin d → L) := by ring
      _ ≤ (h*2^d)*Fintype.card (Fin d → L) := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have hh : visits A y < 2*h := lt_of_not_ge (fun hn => hy ⟨A,ha,hs,hn⟩)
  have hx := (frequency (A:=A) (y:=y) hw).trans_lt
    ((Nat.mul_lt_mul_of_pos_right hh hp).trans_le ht)
  simpa only [visits,A,mem_filter,mem_univ,true_and] using hx

theorem good_labels [Nonempty L] (J K : Type) [Fintype J] [Fintype K] [Nonempty K]
    (hp : 0 < c)
    (hm : 2 * (Fintype.card J * d) ≤ Fintype.card L * c)
    (hs : 16 * (Fintype.card J * d) ≤ c^2)
    (hh : 0 < h) (hle : h ≤ Fintype.card J)
    (hc : 8 * ((Fintype.card (J × K) * (R*2) + 1)^(Fintype.card L * (R*R)) * 2^Fintype.card J)
      ≤ Fintype.card K ^ h) :
    ∃ y : J → Fin d → L, Balanced (Function.uncurry y) c ∧ ¬ Miss (markPoly R) K h y := by
  have ha := miss_count (markPoly (d:=d) (L:=L) R) J K mark_degree hh hle
    (by simpa only [MarkVars,Fintype.card_prod,Fintype.card_fin] using hc)
  have hb := unbalanced_count (J × Fin d) L hp (by simpa using hm) (by simpa using hs)
  let e := (Equiv.curry J (Fin d) L).symm
  obtain ⟨y,h1,h2⟩ := avoid_two e _ _ ha hb
  exact ⟨y,by_contra (fun hn => h2 (mem_filter.mpr ⟨mem_univ _,hn⟩)),
    fun hn => h1 (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩

#print axioms good_labels
#print axioms sample_lift
end
end Astra
