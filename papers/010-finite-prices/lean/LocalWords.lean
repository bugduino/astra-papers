import LexBoth
namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {i B N : ℕ}

abbrev Pad (i N : ℕ) := Fin (N-length i)
abbrev Domain (i N : ℕ) := Word i ⊕ Pad i N
abbrev primary (i N : ℕ) (j : Bits i) : Domain i N := .inl (.inl j)
abbrev field (i N : ℕ) (j : Output i) : Domain i N := .inl (.inr j)
def language (i N : ℕ) := (univ.filter fun x : Domain i N → Bool =>
  x ∘ field i N = (instanceData i).report (x ∘ primary i N)).image word

lemma binary (i N : ℕ) : Binary (language i N) := by
  intro v hv j
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  simp [word]

def bridge (i N : ℕ) : FiberMap (Bits i) (Domain i N) (Output i) (Output i → Bool)
    (language i N) (instanceData i).report where
  ix := primary i N
  inj := Sum.inl_injective.comp Sum.inl_injective
  q := field i N
  pins := Sum.inl_injective.comp Sum.inr_injective
  bits := id
  hit := by
    intro y v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨h,hq⟩ := mem_filter.mp hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨_,(mem_filter.mp hx).2.symm.trans (word_inj hq),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      let z : Domain i N → Bool := Sum.elim (labels (instanceData i).report x) (fun _ => false)
      exact mem_image.mpr ⟨word z,mem_filter.mpr
        ⟨mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩,congrArg word hx⟩,rfl⟩

def scope (i N : ℕ) (j : Labels i) : Finset (Domain i N) :=
  ((fixed i j).image (primary i N)) ∪
  (univ.image (fun a : Fin 15 => field i N (j,a)))

lemma width (i N : ℕ) (j : Labels i) : (scope i N j).card ≤ 16399 := by
  have h := capacity i j
  have he : (univ : Finset (Fin 15)).card ≤ 15 := by simp
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans h) (card_image_le.trans he))

lemma load (x : Domain i N) : (univ.filter fun j => x ∈ scope i N j).card ≤ 160 := by
  rcases x with (a|⟨j,a⟩)|x
  · refine (card_le_card ?_).trans ((repair i).load a)
    intro j h; simp [scope,primary,field] at h ⊢; exact h
  · have hh : (univ.filter fun k => field i N (j,a) ∈ scope i N k) ⊆ {j} := by
      intro k; simp [scope,primary,field]
    exact (card_le_card hh).trans (by simp)
  · simp [scope,primary,field]
#print axioms bridge
#print axioms load
end
end Astra.Finite.Fixed
