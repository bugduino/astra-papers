import OrderBins
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {m q t d l e : ℕ}

def labelsOf (ht : 0 < t) (room : 2^l+m*d/t ≤ q) (x : Moment.Prefix m d l) :=
  Function.curry (orderedBins ht (Function.uncurry (Moment.marks x)) (q:=q)
    (by simpa only [Walk.cube_card,Fintype.card_prod,Fintype.card_fin] using room))

def padIndex (pad : q*t ≤ e*m) : Fin q × Fin t ↪ Fin e × Fin m :=
  Radix.inject (by simpa using pad)

def publicRoutes (ht : 0 < t) (room : 2^l+m*d/t ≤ q) (pad : q*t ≤ e*m) :
    Plans m q t d l := fun x =>
  route (fun a => (padIndex pad a).2) Fin.val (regions (labelsOf ht room x))

lemma public_valid (ht : 0 < t) (room : 2^l+m*d/t ≤ q) (pad : q*t ≤ e*m) :
    Valid e (publicRoutes ht room pad) := by
  intro x
  let y := Moment.marks x
  let f := Function.uncurry (labelsOf ht room x)
  obtain ⟨eq,sz⟩ := bin_law ht (Function.uncurry y) (q:=q)
    (by simpa only [Walk.cube_card,Fintype.card_prod,Fintype.card_fin] using room)
  let r (a : Fin q) := if h : ∃ v, f v = a then Function.uncurry y h.choose else 0
  refine ⟨labelsOf ht room x,r,padIndex pad,?_,?_,rfl⟩
  · intro i j
    have hh : ∃ v, f v = labelsOf ht room x i j := ⟨(i,j),rfl⟩
    unfold r; rw [dif_pos hh]; exact eq _ (i,j) hh.choose_spec
  · intro a
    refine le_trans ?_ (sz a)
    let T := univ.filter fun v => f v = a
    refine (card_le_card (show regions (labelsOf ht room x) a ⊆ T.image Prod.fst from ?_)).trans
      card_image_le
    intro i hi
    simp only [regions,mem_filter,mem_univ,true_and] at hi
    obtain ⟨j,hj⟩ := hi
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

lemma sorted_entry (b : Fin m) (S : Finset (Fin m)) (j : Fin t) :
    let T := S.filter fun i => indexAt Fin.val S i = j.val
    (padded t b Fin.val S j).val =
      if T.card = 0 then b.val else ∑ i ∈ T, i.val := by
  intro T
  unfold padded
  split
  · rename_i h
    obtain ⟨ha,hv⟩ := h.choose_spec
    have he : T = {h.choose} := by
      ext i
      rw [mem_singleton]
      constructor
      · intro hi
        obtain ⟨hs,hi⟩ := mem_filter.mp hi
        rw [←hv] at hi
        exact Fin.ext (le_antisymm (le_of_not_gt (fun h => (index_mono ha h).ne hi.symm))
          (le_of_not_gt (fun h => (index_mono hs h).ne hi)))
      · rintro rfl; exact mem_filter.mpr ⟨ha,hv⟩
    simp [he]
  · rename_i h
    have he : T = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨i,hi⟩
      exact h ⟨i,mem_filter.mp hi⟩
    simp [he]
#print axioms public_valid
end
end Astra.Finite
