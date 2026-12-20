import BlockFaces
namespace Astra.Build
open Astra.Finite
noncomputable section
open Classical Finset Cert
variable {I P J D U O Q E Y Z : Type} [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Fintype O] [Fintype Q] [Fintype E]
  [Fintype Y] [Fintype Z]
  {H M T d e l : ℕ} {F : Finset (V J)}
  {A : Data I P D H} {B : Data O Q E M}

def toJoint (a : FiberMap (I ⊕ O) J U ((P → Bool) × (Q → Bool))
    F (dual A.report B.report)) : Coupled A B F U := by
  refine ⟨⟨a.ix ∘ Sum.inl,a.inj.comp Sum.inl_injective⟩,
    ⟨a.ix ∘ Sum.inr,a.inj.comp Sum.inr_injective⟩,⟨a.q,a.pins⟩,
    fun x y => a.bits (x,y),?_,?_⟩
  · intro x y
    let z := Sum.elim x y
    obtain ⟨w,hw,eq⟩ := mem_image.mp ((a.hit z _).mpr ⟨z,rfl,rfl⟩)
    exact ⟨w,(mem_filter.mp hw).1,funext (fun i => congrFun eq (.inl i)),
      funext (fun i => congrFun eq (.inr i)),(mem_filter.mp hw).2⟩
  · intro x y u hu eq
    let z := Sum.elim x y
    obtain ⟨w,hw,he⟩ := (a.hit z (u ∘ a.ix)).mp
      (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,eq⟩,rfl⟩)
    constructor
    · change ∀ j, form ((u ∘ a.ix) ∘ Sum.inl) _ = _
      rw [he]
      exact A.agrees (w ∘ Sum.inl) x (congrArg Prod.fst hw)
    · change ∀ j, form ((u ∘ a.ix) ∘ Sum.inr) _ = _
      rw [he]
      exact B.agrees (w ∘ Sum.inr) y (congrArg Prod.snd hw)


def pairBlock {I O Y Z : Type} {d e : ℕ} {f : BitVec I → BitVec Y} {g : BitVec O → BitVec Z}
    (hf : Block id f d) (hg : Block id g e) :=
  let left : Block id (fun x : BitVec (I ⊕ O) => f (x ∘ Sum.inl)) d :=
    (hf.pull (fun x : BitVec (I ⊕ O) => x ∘ Sum.inl)).inputs id Sum.inl (fun _ => rfl)
  let right : Block id (fun x : BitVec (I ⊕ O) => g (x ∘ Sum.inr)) e :=
    (hg.pull (fun x : BitVec (I ⊕ O) => x ∘ Sum.inr)).inputs id Sum.inr (fun _ => rfl)
  left.join right

variable [Radix I] [Radix O] [Radix Y] [Radix Z]
def couple {f : (I → Bool) → Y → Bool} {g : (O → Bool) → Z → Bool}
    (hf : Block id f d) (hg : Block id g e)
    (u : BitVec P → BitVec Y) (v : BitVec Q → BitVec Z)
    (ua : ∀ x, u (A.report x) = f x) (vb : ∀ y, v (B.report y) = g y)
    (ea : ∀ x y, f x = f y ↔ A.report x = A.report y)
    (eb : ∀ x y, g x = g y ↔ B.report x = B.report y)
    (hn : Fintype.card I + Fintype.card O + 3*((d + Fintype.card Y) + (e + Fintype.card Z)) ≤ 4*l)
    (hl : CNF.need l ((d + Fintype.card Y) + (e + Fintype.card Z)) ≤ l) :
    Coupled A B (CNF.flagged l) (CNF.Fix l) := by
  let w (x : I ⊕ O → Bool) := Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))

  let cp : Block id w (d+e) := pairBlock hf hg
  have eq (x y) : w x = w y ↔ dual A.report B.report x = dual A.report B.report y := by
    simp only [dual,Prod.mk.injEq,←ea,←eb]
    constructor
    · exact fun h => ⟨funext (fun i => congrFun h (.inl i)),funext (fun i => congrFun h (.inr i))⟩
    · rintro ⟨u,v⟩
      unfold w; rw [u,v]
  have hx : d+e+Fintype.card (Y ⊕ Z) = (d + Fintype.card Y) + (e + Fintype.card Z) := by
    rw [Fintype.card_sum]; omega

  exact toJoint (faces cp _ (fun t => Sum.elim (u t.1) (v t.2))
    (fun x => by simp only [dual,ua,vb]; rfl) eq (by rw [hx,Fintype.card_sum]; exact hn)
    (by rw [hx]; exact hl))
#print axioms couple
end
end Astra.Build
