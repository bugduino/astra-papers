import Factory
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {X Y I P J D U T : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Fintype T] {H r d B : ℕ}

lemma average {G : X → Prop} {S : X × Y → Prop}
    (failure : Rate (fun x => ¬G x) (2/2^r))
    (ok : ∀ x, G x → Rate (fun y => S (x,y)) (4/2^r)) :
    Rate S (6/2^r) := by
  rw [show (6:ℝ)/2^r = 2/2^r + 4/2^r by ring]
  refine Rate.union (A:=fun u => ¬G u.1) (B:=fun u => G u.1 ∧ S u)
    (fun u hs => or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h,hs⟩)
    (by_right fun _ => failure) (by_left ?_)
  intro x
  by_cases hx : G x
  · exact le_trans (ntrue_le (fun _ h => h.2)) (ok x hx)
  · unfold Rate
    rw [ntrue_small (fun y h => hx h.1)]
    positivity

abbrev Layout (I U P T : Type) := I ⊕ ((U ⊕ P) ⊕ T)
variable (A : X → Data I P D H) (tag : X ↪ (U → Bool)) (extra : (T → Bool) → Prop)

def tagged : Finset (V (Layout I U P T)) :=
  (univ.filter fun y : Layout I U P T → Bool =>
    extra (fun t => y (.inr (.inr t))) ∧
    ∃ x, (fun j => y (.inr (.inl j))) =
      Sum.elim (tag x) ((A x).report (y ∘ Sum.inl))).image word

lemma tagged_binary : Binary (tagged A tag extra) := by
  intro v hv i
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  unfold word; split <;> simp

def port (empty : extra (fun _ => false)) (x : X) :
    FiberMap I (Layout I U P T) (U ⊕ P) (P → Bool) (tagged A tag extra) (A x).report where
  ix := Sum.inl
  inj := Sum.inl_injective
  q := Sum.inr ∘ Sum.inl
  pins := Sum.inr_injective.comp Sum.inl_injective
  bits := Sum.elim (tag x)
  hit := by
    intro y v
    constructor
    · intro he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      obtain ⟨hw,hq⟩ := mem_filter.mp hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      obtain ⟨z,hz⟩ := (mem_filter.mp ha).2.2
      have hh := word_inj (show word (fun j => a (.inr (.inl j))) =
        word (Sum.elim (tag x) ((A x).report y)) from hq)
      have zx : z = x := tag.injective (funext fun j => congrFun (hz.symm.trans hh) (.inl j))
      subst z
      exact ⟨a ∘ Sum.inl,funext (fun j => congrFun (hz.symm.trans hh) (.inr j)),rfl⟩
    · rintro ⟨z,hz,rfl⟩
      let a : Layout I U P T → Bool :=
        Sum.elim z (Sum.elim (Sum.elim (tag x) ((A x).report y)) (fun _ => false))
      refine mem_image.mpr ⟨word a,mem_filter.mpr ⟨mem_image.mpr ⟨a,?_,rfl⟩,rfl⟩,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,empty,x,congrArg (Sum.elim (tag x)) hz.symm⟩

end
end Astra.Finite
