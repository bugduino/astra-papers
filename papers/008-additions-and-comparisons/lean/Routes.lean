import Lists
namespace Astra
noncomputable section
open Classical Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {d c w t : ℕ}

def places (group : I → J) (y : J → Fin d → L) (l : L) :=
  univ.filter fun i => ∃ j, y (group i) j = l

lemma place_count (group : I → J) (hw : ∀ j, (univ.filter fun i => group i = j).card ≤ w)
    (y : J → Fin d → L) (hb : Balanced (Function.uncurry y) c) (l : L) :
    (places group y l).card ≤ c*w := by
  let B := univ.filter fun a : J × Fin d => y a.1 a.2 = l
  let F := fun a : J × Fin d => univ.filter fun i => group i = a.1
  have hs : places group y l ⊆ B.biUnion F := by
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨(group i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ w (fun a _ => hw a.1)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hb _)

def indexAt (key : I → ℕ) (S : Finset I) (i : I) := (S.filter fun a => key a < key i).card
def padded (t : ℕ) (base : I) (key : I → ℕ) (S : Finset I) (j : Fin t) : I :=
  if h : ∃ a ∈ S, indexAt key S a = j.val then h.choose else base

lemma index_mono {key : I → ℕ} {S : Finset I} {i j : I} (hi : i ∈ S) (h : key i < key j) :
    indexAt key S i < indexAt key S j := by
  apply card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2).trans h⟩
  · intro hn
    exact lt_irrefl _ (mem_filter.mp (hn (mem_filter.mpr ⟨hi,h⟩))).2

lemma padded_inc {key : I → ℕ} (hk : Function.Injective key) {S : Finset I}
    {i : I} (hi : i ∈ S) (ht : S.card ≤ t) (base : I) :
    i ∈ Set.range (padded t base key S) := by
  have hb : indexAt key S i < t := (card_lt_card (filter_ssubset.mpr
    ⟨i,hi,lt_irrefl (key i)⟩)).trans_le ht
  let j : Fin t := ⟨_,hb⟩
  have he : ∃ a ∈ S, indexAt key S a = j.val := ⟨i,hi,rfl⟩
  refine ⟨j,?_⟩
  rw [padded,dif_pos he]
  obtain ⟨ha,hv⟩ := he.choose_spec
  change indexAt key S _ = indexAt key S i at hv
  apply hk
  exact le_antisymm (le_of_not_gt (fun h => (index_mono hi h).ne hv.symm))
    (le_of_not_gt (fun h => (index_mono ha h).ne hv))

def routes (t : ℕ) (base : I) (key : I → ℕ) (group : I → J)
    (y : J → Fin d → L) (l : L) := padded t base key (places group y l)

theorem spreading_lists [Nonempty L] (K : Type) [Fintype K] [Nonempty K]
    {h δ k R : ℕ} (base : I) {key : I → ℕ} (hk : Function.Injective key)
    (group : I → J) (hw : ∀ j, (univ.filter fun i => group i = j).card ≤ w)
    (hd : 0 < d) (hp : 0 < c)
    (hm : 2 * (Fintype.card J * d) ≤ Fintype.card L * c)
    (hs : 16 * (Fintype.card J * d) ≤ c^2)
    (hh : 0 < h) (hle : h ≤ Fintype.card J)
    (hc : 8 * ((Fintype.card (J × K) * (R*2) + 1)^(Fintype.card L * (R*R)) * 2^Fintype.card J)
      ≤ Fintype.card K ^ h)
    (ht : 2*h*w ≤ δ) (hw' : 0 < w)
    (hr : 2*Fintype.card (J × K)*R ≤ h*2^d)
    (fit : c*w ≤ t) (gap : 2*k < R) :
    ∃ y : J → Fin d → L, Spreads (routes t base key group y) R k δ := by
  obtain ⟨y,hb,hy⟩ := good_labels J K hp hm hs hh hle hc
  refine ⟨y,spread_of_samples _ _ ?_ gap (sample_lift K hd group hw ht hw' hr y hy)⟩
  intro i j
  exact padded_inc hk (mem_filter.mpr ⟨mem_univ _,j,rfl⟩) ((place_count group hw y hb _).trans fit) _

#print axioms spreading_lists
end
end Astra
