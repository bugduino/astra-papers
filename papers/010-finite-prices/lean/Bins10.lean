import SpreadHash
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I Q : Type} [Fintype I] [Fintype Q] {h : ℕ}

def bins (y : Stubs I → Q) : Groups I Q := fun j =>
  (univ.filter fun i => y i = j).image Prod.fst

lemma bins_mem (y : Stubs I → Q) (i : I) (j : Q) :
    i ∈ bins y j ↔ ∃ k, y (i,k) = j := by
  constructor
  · intro hi
    obtain ⟨⟨a,k⟩,he,rfl⟩ := mem_image.mp hi
    exact ⟨k,(mem_filter.mp he).2⟩
  · rintro ⟨k,rfl⟩
    exact mem_image.mpr ⟨(i,k),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

lemma Hits_eq (y : Stubs I → Q) (E : Finset I) : Hits (bins y) E = (edges E).image y := by
  ext j
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (mem_filter.mp h).2
    obtain ⟨t,ht⟩ := (bins_mem _ _ _).mp (mem_inter.mp hu).1
    exact mem_image.mpr ⟨(u,t),mem_product.mpr ⟨(mem_inter.mp hu).2,mem_univ _⟩,ht⟩
  · intro h
    obtain ⟨⟨i,t⟩,he,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,i,mem_inter.mpr
      ⟨(bins_mem _ _ _).mpr ⟨t,rfl⟩,(mem_product.mp he).1⟩⟩

lemma bins_load (y : Stubs I → Q) (u : I) : (univ.filter fun q => u ∈ bins y q).card ≤ 8 := by
  have he : (univ.filter fun q => u ∈ bins y q) =
      univ.image (fun i => y (u,i)) := by ext; simp [bins_mem]
  rw [he]
  exact card_image_le.trans (by simp)

theorem Expands.peel {y : Stubs I → Q} (exp : Expands y h) : Peel (bins y) 8 5 h := by
  refine ⟨bins_load y,fun E ne small => ?_⟩
  let G := bins y
  let H := Hits G E
  have he : 6*E.card < H.card := by rw [show H = _ from Hits_eq y E]; exact exp E ne small
  have deg : ∑ j ∈ H, (G j ∩ E).card ≤ E.card*8 := by
    calc
      _ = ∑ i ∈ E, (H.filter fun j => i ∈ G j).card := by
        have eq (j) : G j ∩ E = E.filter (· ∈ G j) := by ext; simp [and_comm]
        simp only [eq,card_filter]
        rw [sum_comm]
      _ ≤ _ := by
        simpa using sum_le_sum (s:=E) (f:=fun i => (H.filter fun j => i ∈ G j).card)
          (g:=fun _ => 8) fun i _ =>
            (card_le_card (filter_subset_filter _ (subset_univ H))).trans (bins_load y i)
  by_contra! h
  have low : (∑ j ∈ H, ∑ i ∈ E, if G j ∩ E = {i} then 1 else 0) ≤ E.card*4 := by
    rw [sum_comm]
    have hi (i) (hi : i ∈ E) : (∑ j ∈ H, if G j ∩ E = {i} then 1 else 0) ≤ 4 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact (card_le_card (filter_subset_filter _ (subset_univ H))).trans
        (Nat.le_of_lt_succ (h i hi))
    simpa using sum_le_sum (s:=E) hi
  have enough (j) (hj : j ∈ H) : 2 ≤
      (G j ∩ E).card + ∑ i ∈ E, if G j ∩ E = {i} then 1 else 0 := by
    have non := card_pos.mpr (show (G j ∩ E).Nonempty from (mem_filter.mp hj).2)
    by_cases one : (G j ∩ E).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp one
      have mem : i ∈ E := (mem_inter.mp (show i ∈ G j ∩ E by simp [hi])).2
      have t : 1 ≤ ∑ u ∈ E, if G j ∩ E = {u} then 1 else 0 := by
        have := single_le_sum (s:=E) (f:=fun u => if G j ∩ E = {u} then 1 else 0)
          (fun _ _ => Nat.zero_le _) mem
        dsimp only at this; rwa [if_pos hi] at this
      omega
    · omega
  have w := sum_le_sum enough
  rw [sum_const,smul_eq_mul,sum_add_distrib] at w
  omega

end
end Astra.Finite
