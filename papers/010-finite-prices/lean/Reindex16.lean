import FixedGraph
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I Q J : Type} [Fintype I] [Fintype Q] [Fintype J] {a b h : ℕ}

def reindex (e : I ≃ J) (G : Groups I Q) : Groups J Q := fun j => (G j).image e

lemma reindex_bound (e : I ≃ J) (G : Groups I Q) (hc : ∀ i, (G i).card ≤ 16384) :
    ∀ i, (reindex e G i).card ≤ 16384 := fun j => card_image_le.trans (hc j)

lemma Peel.reindexing (e : I ≃ J) {G : Groups I Q} (p : Peel G a b h) :
    Peel (reindex e G) a b h := by
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    simpa [reindex,e.injective.eq_iff] using p.load i
  intro S hs hi
  obtain ⟨i,mem,he⟩ := p.next (S.image e.symm) (hs.image _) (card_image_le.trans hi)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
  refine ⟨j,hj,he.trans (card_le_card ?_)⟩
  intro q hq
  have heq := (mem_filter.mp hq).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  ext x
  have eq := Finset.ext_iff.mp heq (e.symm x)
  simp only [mem_inter,mem_singleton,mem_image, e.symm.injective.eq_iff] at eq
  simpa [reindex,Equiv.apply_eq_iff_eq_symm_apply] using eq

namespace Fixed
set_option synthInstance.maxSize 4096
def relabeled {m i : ℕ} (e : Bits i ≃ Fin m) := reindex e (fixed i)
lemma re_cap {m i : ℕ} (e : Bits i ≃ Fin m) : ∀ j, (relabeled e j).card ≤ 16384 :=
  reindex_bound e _ (capacity i)
lemma re_peel {m i : ℕ} (e : Bits i ≃ Fin m) :
    Peel (relabeled e) 160 100 (dist i) := (repair i).reindexing e
end Fixed
end
end Astra.Finite
