import GateStep

/-! Theorem 1 on binary strings. Both hardness and membership use
fixed machines with polynomial clocks. Every source maps into the
promised graph class, on yes and no instances alike. -/
namespace Study003.Language
open Tape Uniform Stream.Matrix Domain Representation Graph Orders

abbrev Decision := List Bool → Prop

def Reduces (L D : Decision) (f : List Bool → List Bool) : Prop :=
  Feed.Writes f ∧ ∀ x, L x ↔ D (f x)

def Complete (m : Mode) (D : Decision) : Prop :=
  balanced m D ∧ source m D ∧ ∀ L, source m L → ∃ f, Reduces L D f

/-- The two matrices use the same labels. Under one common relabeling
they are exactly the extensions of the marked order by a single leaf. -/
def Related (xs ys : List Bool) : Prop :=
  Good xs ∧ Paired.legal ys ∧ (∀ b, HeightTwo (Paired.rel ys b)) ∧
  ∃ (V : Type) (_ : Fintype V) (R : V → V → Prop) (z : Bool → V),
    Describes xs R z ∧ HeightTwo R ∧ z false ≠ z true ∧ (∀ b v, ¬ R (z b) v) ∧
    ∃ e : Option V ≃ Fin (orderSize ys),
      ∀ b i j, Paired.rel ys b (e i) (e j) ↔ leaf R (z b) i j

theorem uniform_reductions {m : Mode} {L : Decision} (h : source m L) :
    ∃ a b : Program,
      (∀ t, Reduces L (yes t m) (build a b)) ∧
      Reduces L (Paired.yes m) (Paired.paired a b) ∧
      ∀ x, Related (build a b x) (Paired.paired a b x) := by
  obtain ⟨a,b,_,_,proof⟩ := reductions h
  obtain ⟨hm,hp⟩ := Stacks.Layout.Gate.writers a b
  refine ⟨a,b,fun t => ⟨hm,fun x => (proof x).2.2.2.2 t⟩,⟨hp,?_⟩,?_⟩
  · intro x
    obtain ⟨_,_,u,_,e⟩ := proof x
    have H := (e .leaf).trans (reduce a b x .leaf m)
    obtain ⟨_,_,eq,gt⟩ := Paired.preserve u
    cases m
    · exact H.trans eq.symm
    · exact H.trans gt.symm
  · intro x
    obtain ⟨_,_,u,g,_⟩ := proof x
    obtain ⟨legal,shape,_⟩ := Paired.preserve u
    obtain ⟨V,inst,R,z,_,d,_,ok⟩ := u
    refine ⟨g,legal,shape,V,inst,R,z,d,ok.common,ok.distinct,?_,Paired.matrix_iso d⟩
    rintro (_|_)
    · exact ok.maximal.1
    · exact ok.maximal.2

theorem complete (t : Test) (m : Mode) : Complete m (yes t m) := by
  refine ⟨membership t m,pair_membership t m,fun L h => ?_⟩
  obtain ⟨a,b,k,_⟩ := uniform_reductions h
  exact ⟨build a b,k t⟩

theorem pair_complete (m : Mode) : Complete m (Paired.yes m) := by
  have H := Paired.membership m
  refine ⟨H,to_source H,fun L h => ?_⟩
  obtain ⟨a,b,_,k,_⟩ := uniform_reductions h
  exact ⟨Paired.paired a b,k⟩

theorem theorem_one :
    Complete .tie (yes .leaf .tie) ∧ Complete .greater (yes .leaf .greater) ∧
    Complete .tie (yes .order .tie) ∧ Complete .greater (yes .order .greater) ∧
    Complete .tie (Paired.yes .tie) ∧ Complete .greater (Paired.yes .greater) ∧
    ∀ m L, source m L → ∃ f g,
      (∀ t, Reduces L (yes t m) f) ∧ Reduces L (Paired.yes m) g ∧
      ∀ x, Related (f x) (g x) := by
  refine ⟨complete ..,complete ..,complete ..,complete ..,pair_complete _,pair_complete _,
    fun _ _ h => ?_⟩
  obtain ⟨a,b,H⟩ := uniform_reductions h
  exact ⟨build a b,Paired.paired a b,H⟩

#print axioms uniform_reductions
#print axioms theorem_one

end Study003.Language
