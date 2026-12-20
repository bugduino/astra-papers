import CoupledPrice
import PackedPowers
namespace Astra.Finite
noncomputable section
open Classical Finset Cert
variable {I P J D U O Q E Y Z : Type} [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Fintype O] [Fintype Q] [Fintype E]
  [Fintype Y] [Fintype Z]
  {H M T d e l : ℕ} {F : Finset (V J)}
  {A : Data I P D H} {B : Data O Q E M}

lemma embed_cert {f : (I → Bool) → Y → Bool}
    (p : I → O) (hf : Proves (Inputs I) (Signal f) d) :
    Proves (Inputs O) (Signal (fun z => f (z ∘ p))) d := by
  obtain ⟨S,hs,valid,ok⟩ := hf
  let copy (a : Clause (I → Bool)) : Clause (O → Bool) :=
    fun j => ((a j).1,fun z => (a j).2 (z ∘ p))
  refine ⟨S.image copy,card_image_le.trans hs,?_,?_⟩
  · intro z c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact valid (z ∘ p) a ha
  intro z r hz hr j
  let v : State (I → Bool) := fun w => r fun t => w (t ∘ p)
  exact ok (z ∘ p) v (fun i => hz (p i))
    (fun c hc => hr _ (mem_image.mpr ⟨c,hc,rfl⟩)) j

def dual {I O C R : Type} (f : (I → Bool) → C) (g : (O → Bool) → R)
    (x : I ⊕ O → Bool) := (f (x ∘ Sum.inl),g (x ∘ Sum.inr))

lemma to_joint (a : FiberMap (I ⊕ O) J U ((P → Bool) × (Q → Bool))
    F (dual A.report B.report)) : Nonempty (Coupled A B F U) := by
  refine ⟨⟨⟨a.ix ∘ Sum.inl,a.inj.comp Sum.inl_injective⟩,
    ⟨a.ix ∘ Sum.inr,a.inj.comp Sum.inr_injective⟩,⟨a.q,a.pins⟩,
    fun x y => a.bits (x,y),?_,?_⟩⟩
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

theorem double_cert {f : (I → Bool) → Y → Bool} {g : (O → Bool) → Z → Bool}
    (hf : Proves (Inputs I) (Signal f) d) (hg : Proves (Inputs O) (Signal g) e)
    (ea : ∀ x y, f x = f y ↔ A.report x = A.report y)
    (eb : ∀ x y, g x = g y ↔ B.report x = B.report y)
    (hp : 0 < l)
    (hn : Fintype.card I + Fintype.card O + 3*((d + Fintype.card Y) + (e + Fintype.card Z)) ≤ 4*l)
    (hl : CNF.need l ((d + Fintype.card Y) + (e + Fintype.card Z)) ≤ l) :
    Nonempty (Coupled A B (CNF.flagged l) (CNF.Fix l)) := by
  let w (x : I ⊕ O → Bool) := Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))
  have cp : Proves (Inputs (I ⊕ O)) (Signal w) (d+e) := by
    refine ((embed_cert Sum.inl hf).join (embed_cert Sum.inr hg)).post ?_
    rintro x v _ he (i|i)
    · exact he.1 i
    · exact he.2 i
  have eq (x y) : w x = w y ↔ dual A.report B.report x = dual A.report B.report y := by
    simp only [dual,Prod.mk.injEq,←ea,←eb]
    constructor
    · exact fun h => ⟨funext (fun i => congrFun h (.inl i)),funext (fun i => congrFun h (.inr i))⟩
    · rintro ⟨u,v⟩
      unfold w; rw [u,v]
  have hx : d+e+Fintype.card (Y ⊕ Z) = (d + Fintype.card Y) + (e + Fintype.card Z) := by
    rw [Fintype.card_sum]; omega
  obtain ⟨a⟩ := cert_transfer _ _ cp eq hp (by rw [hx,Fintype.card_sum]; exact hn)
    (by rw [hx]; exact hl)
  exact to_joint a
#print axioms double_cert
end
end Astra.Finite
