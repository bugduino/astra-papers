import ListRank
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {R k h d t e : ℕ}

def route (pad : L × Fin t → I) (key : I → ℕ) (sets : L → Finset I) (i : L) (j : Fin t) :=
  padded t (pad (i,j)) key (sets i) j

lemma route_load (pad : L × Fin t → I) (key : I → ℕ) (sets : L → Finset I)
    (i : L) (c : I → ℕ) :
    ∑ j, c (route pad key sets i j) ≤ (∑ j, c (pad (i,j))) + ∑ a ∈ sets i, c a := by
  calc
    _ ≤ ∑ j : Fin t, (c (pad (i,j)) +
        ∑ a ∈ sets i, if indexAt key (sets i) a = j.val then c a else 0) := by
      apply sum_le_sum
      intro j _
      unfold route padded
      split
      · rename_i h
        have hi := h.choose_spec
        apply le_trans _ (Nat.le_add_left _ _)
        have eq := single_le_sum (s:=sets i)
          (f:=fun a => if indexAt key (sets i) a = j.val then c a else 0)
          (fun _ _ => Nat.zero_le _) hi.1
        simpa only [if_pos hi.2] using eq
      · exact Nat.le_add_right _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply Nat.add_le_add_left
      rw [sum_comm]
      apply sum_le_sum
      intro a _
      by_cases h : indexAt key (sets i) a < t
      · let r : Fin t := ⟨_,h⟩
        have he (j : Fin t) : indexAt key (sets i) a = j.val ↔ r = j := Iff.symm (Fin.ext_iff (a:=r) (b:=j))
        simp [he]
      · have ne (j : Fin t) : indexAt key (sets i) a ≠ j.val := by omega
        simp [ne]

lemma pad_load (u : L × Fin t ↪ Fin e × I) (c : I → ℕ) :
    ∑ i, ∑ j, c (u (i,j)).2 ≤ e * ∑ a, c a := by
  rw [← Fintype.sum_prod_type' (fun i j => c (u (i,j)).2)]
  have he : ∑ v ∈ univ.image u, c v.2 ≤ ∑ v : Fin e × I, c v.2 :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [sum_image u.injective.injOn,Fintype.sum_prod_type (fun v => c v.2)] at he
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using he

def regions (y : I → Fin d → L) (i : L) := univ.filter (fun a => ∃ j, y a j = i)
lemma region_load (y : I → Fin d → L) (c : I → ℕ) :
    ∑ i, ∑ a ∈ regions y i, c a ≤ d * ∑ a, c a := by
  unfold regions
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  have eq : (univ.filter fun i => ∃ j, y a j = i) = univ.image (y a) := by ext; simp
  rw [← sum_filter,eq,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_image_le.trans (by simp))

theorem routes_ok [Nonempty L] {key : I → ℕ} (hk : Function.Injective key)
    (u : L × Fin t ↪ Fin e × I) (y : I → Fin d → L)
    (sz : ∀ i, (regions y i).card ≤ t) (sm : Samples y R R h) :
    let p := route (fun a => (u a).2) key (regions y)
    Dense p (e+d) ∧ Cover p R h := by
  constructor
  · intro c
    have load := sum_le_sum (s:=univ) (fun i _ =>
      route_load (fun a => (u a).2) key (regions y) i c)
    rw [sum_add_distrib] at load
    rw [add_mul]
    exact load.trans (Nat.add_le_add (pad_load u c) (region_load y c))
  · intro U far large
    refine many_views _ y ?_ sm far large
    intro i j
    have mem : i ∈ regions y (y i j) := mem_filter.mpr ⟨mem_univ _,j,rfl⟩
    have le : indexAt key (regions y (y i j)) i < t :=
      (card_lt_card (filter_ssubset.mpr ⟨i,mem,lt_irrefl (key i)⟩)).trans_le (sz _)
    let w : Fin t := ⟨_,le⟩
    refine ⟨w,?_⟩
    have he : ∃ a ∈ regions y (y i j), indexAt key (regions y (y i j)) a = w.val := ⟨i,mem,rfl⟩
    rw [route,padded,dif_pos he]
    obtain ⟨ha,hv⟩ := he.choose_spec
    change indexAt key _ _ = indexAt key _ i at hv
    apply hk
    exact le_antisymm (le_of_not_gt (fun h => (index_mono mem h).ne hv.symm))
      (le_of_not_gt (fun h => (index_mono ha h).ne hv))
end
end Astra.Finite
