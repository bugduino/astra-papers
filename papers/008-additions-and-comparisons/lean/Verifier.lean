import Decision
namespace Astra
noncomputable section
open Classical Finset
variable {N L : ℕ} {s : Layout}

/-- Search only the table, with a second scan for the rank.
The base coordinate fills every slot without a match. -/
def Layout.slot (s : Layout) (y : s.Names) (l : Fin s.l) (j : Fin s.t)
    (x : s.Pos → Bool) : Prop :=
  let S := places s.group y l
  let matchAt := fun i => i ∈ S ∧ indexAt s.key S i = j.val
  (∃ i, matchAt i ∧ x i = true) ∨ ((∀ i, ¬ matchAt i) ∧ x s.base = true)

theorem Layout.slot_spec (y : s.Names) (l : Fin s.l) (j : Fin s.t) (x : s.Pos → Bool) :
    s.slot y l j x ↔ x (s.lists y l j) = true := by
  let S := places s.group y l
  unfold Layout.slot Layout.lists routes padded
  dsimp only
  split
  next h =>
    obtain ⟨ha,hv⟩ := h.choose_spec
    constructor
    · rintro (⟨i,⟨hi,he⟩,hx⟩|⟨h0,_⟩)
      · have ht := he.trans hv.symm
        have eq : i = h.choose := s.key_inj (le_antisymm
          (le_of_not_gt (fun hl => (index_mono ha hl).ne ht.symm))
          (le_of_not_gt (fun hl => (index_mono hi hl).ne ht)))
        exact eq ▸ hx
      · exact (h0 _ ⟨ha,hv⟩).elim
    · exact fun hx => Or.inl ⟨_,⟨ha,hv⟩,hx⟩
  next h =>
    constructor
    · rintro (⟨i,⟨hi,he⟩,_⟩|⟨_,hx⟩)
      · exact (h ⟨_,hi,he⟩).elim
      · exact hx
    · exact fun hx => Or.inr ⟨fun i hi => h ⟨i,hi⟩,hx⟩

def Layout.scan (s : Layout) (H : s.Header) (x : s.Pos → Bool) : s.Values :=
  ((fun i => s.axis H.1 (fun j => x (i,j)),fun j => s.axis H.1 (fun i => x (i,j))),
    fun l a => truncate s.v (matrixTotal H.2.2 (fun j => decide (s.slot H.2.1 l j x)) a))

lemma Layout.scan_eq (H : s.Header) (x : s.Pos → Bool) : s.scan H x = s.report H x := by
  have he (l : Fin s.l) : (fun j => decide (s.slot H.2.1 l j x)) = x ∘ s.lists H.2.1 l := by
    funext j
    simp [slot_spec]
  simp only [scan,report,he]

namespace Study
def test (z : Bits N) : Prop :=
  if h : Scales.threshold ≤ N then
    let x := z ∘ Layout.tableIx (Scales.room h)
    let b := z ∘ Layout.fieldIx (Scales.room h)
    let p := Layout.packet (Scales.fits h)
    let H := (p.get b).1
    b = p.put (H,(Scales.layout h).scan H x) ∧ CNF.side _ (z ∘ Layout.tailIx (Scales.room h))
  else CNF.side N z

theorem membership (z : Bits N) : word z ∈ words N ↔ test z := by
  rw [words,test]
  split
  next h =>
    rw [Scales.family,dif_pos h,Layout.mem_language]
    simp only [Layout.scan_eq]
    constructor
    · rintro ⟨x,hx,he⟩
      exact word_inj he ▸ hx
    · exact fun hh => ⟨z,hh,rfl⟩
  next =>
    constructor
    · intro hz
      obtain ⟨x,hx,he⟩ := mem_image.mp hz
      exact word_inj he ▸ (mem_filter.mp hx).2
    · exact fun hz => mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
end Study
#print axioms Study.membership
end
end Astra
