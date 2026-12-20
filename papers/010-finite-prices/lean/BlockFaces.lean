import BlockCNF
namespace Astra.Build
noncomputable section
open Classical Finset Finite CNF
variable {I Y C : Type} [Fintype I] [Fintype Y] [Radix I] [Radix Y]
  {l d n : ℕ} {g : BitVec I → BitVec Y}

def faces (v : Block id g d) (r : BitVec I → C) (convert : C → BitVec Y)
    (eq : ∀ x, convert (r x) = g x) (same : ∀ x y, g x = g y ↔ r x = r y)
    (hn : Fintype.card I + 3*(d+Fintype.card Y) ≤ 4*l)
    (hl : need l (d+Fintype.card Y) ≤ l) :
    FiberMap I (Fin (5*l+1)) (Fix l) C (flagged l) r := by
  let a : (I ⊕ Fin d) ↪ Fin (4*l) := Radix.inject (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
  let pos := a ∘ Sum.inl
  let p := assignment (L:=l) le_rfl
  have inj : Function.Injective p := by
    intro i j e
    simpa [p,assignment,Fin.ext_iff] using e
  let make := fun c => encode (formula v a (convert c)) le_rfl hl
  refine ⟨p ∘ pos,inj.comp (a.injective.comp Sum.inl_injective),pins le_rfl,pin_inj l,
    fun c => lock (make c),?_⟩
  intro y z
  let G := pinned (flagged l) (pins (L:=l) le_rfl) (lock (make (r y)))
  let F := formula v a (convert (r y))
  have hr (u : V (Fin (4*l))) :
      u ∈ project p G ↔ ∃ x, Satisfies F x ∧ u = word x :=
    formula_face F (L:=l) le_rfl hl u
  have ht (x : BitVec I) : (∃ w, Satisfies F w ∧ w ∘ pos = x) ↔ r x = r y :=
    (matches_formula v a (convert (r y)) x).trans (by rw [eq,same])
  constructor
  · intro hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,he⟩ := (hr _).mp (mem_image.mpr ⟨b,hb,rfl⟩ : b ∘ p ∈ project p G)
    exact ⟨_,(ht _).mp ⟨u,hu,rfl⟩,congrArg (fun w => w ∘ pos) he⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (ht x).mpr hx
    obtain ⟨b,hb,he⟩ := mem_image.mp ((hr (word u)).mpr ⟨u,hu,rfl⟩)
    exact mem_image.mpr ⟨b,hb,congrArg (fun w => w ∘ pos) he⟩
#print axioms faces
end
end Astra.Build
