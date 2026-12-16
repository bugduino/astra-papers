import Comparison

/-!
Recognition of the domain in Theorem 1 of Study 003. A string must
have exactly the declared length, a connected strict order of height
two, and two one-hot vectors marking different maximal vertices.
The degree restrictions are needed only on the hardness instances.
-/
namespace Study003.Domain
open Relation Finset Orders Representation Uniform
variable {A : Type} [Fintype A] {n : ℕ}

def extend (r : Fin n → Fin n → Bool) (s : Finset (Fin n)) :=
  s ∪ (univ.filter fun y => ∃ x ∈ s, r x y = true ∨ r y x = true)

def reach (r : Fin n → Fin n → Bool) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | t+1 => extend r (reach r x t)

variable (r : Fin n → Fin n → Bool) (x : Fin n)

theorem mono (t : ℕ) : reach r x t ⊆ reach r x (t+1) := subset_union_left

theorem path {t : ℕ} {y : Fin n} (h : y ∈ reach r x t) :
    EqvGen (fun i j => r i j = true) x y := by
  induction t generalizing y with
  | zero =>
    rw [reach,mem_singleton] at h
    subst y
    exact .refl _
  | succ t ih =>
    rcases mem_union.mp h with old | new
    · exact ih old
    obtain ⟨z,hz,hzy|hyz⟩ := (mem_filter.mp new).2
    · exact .trans _ _ _ (ih hz) (.rel _ _ hzy)
    · exact .trans _ _ _ (ih hz) (.symm _ _ (.rel _ _ hyz))

theorem closed {t : ℕ} (same : reach r x (t+1) ⊆ reach r x t) {i j : Fin n}
    (h : EqvGen (fun a b => r a b = true) i j) :
    i ∈ reach r x t ↔ j ∈ reach r x t := by
  induction h with
  | rel i j he =>
    exact ⟨fun hi => same (mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_univ _,i,hi,.inl he⟩))),fun hj => same (mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_univ _,j,hj,.inr he⟩)))⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h g => exact h.trans g

theorem self_mem (t : ℕ) : x ∈ reach r x t := by
  induction t with
  | zero => simp [reach]
  | succ t ih => exact mono r x t ih

theorem grows {y : Fin n} (h : EqvGen (fun i j => r i j = true) x y)
    (t : ℕ) (miss : y ∉ reach r x t) : t+1 ≤ (reach r x t).card := by
  induction t with
  | zero => simp [reach]
  | succ t ih =>
    have old : y ∉ reach r x t := fun hy => miss (mono r x t hy)
    have lt : reach r x t ⊂ reach r x (t+1) :=
      ⟨mono r x t,fun he => old ((closed r x he h).mp (self_mem r x t))⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih old) (card_lt_card lt))

theorem reaches (y : Fin n) :
    y ∈ reach r x n ↔ EqvGen (fun i j => r i j = true) x y := by
  refine ⟨path r x,fun h => ?_⟩
  by_contra miss
  have := (grows r x h n miss).trans (card_le_univ _)
  rw [Fintype.card_fin] at this
  omega

/-- Conditions on an abstract poset without any assumed numbering. -/
structure Instance (R : A → A → Prop) (z : Bool → A) : Prop where
  edge : ∃ x y, R x y
  height : ∀ i j k, ¬ (R i j ∧ R j k)
  connected : ∀ x y, EqvGen R x y
  distinct : z false ≠ z true
  maximal : ∀ b y, ¬ R (z b) y

omit [Fintype A] in
theorem Instance.strict {R : A → A → Prop} {z : Bool → A} (h : Instance R z) :
    Irreflexive R ∧ Transitive R :=
  ⟨fun i e => h.height i i i ⟨e,e⟩,fun i j k u v => False.elim (h.height i j k ⟨u,v⟩)⟩

theorem Instance.exists_ext {R : A → A → Prop} {z : Bool → A} (h : Instance R z) :
    Nonempty (Ext R (Fintype.card A)) := by
  classical
  let p (x : A) := ∃ y, R x y
  let L := {x // p x}
  let U := {x // ¬p x}
  let f : L ⊕ U ≃ A := Equiv.sumCompl p
  let E (i : L) (j : U) := R i.val j.val
  obtain ⟨g,hg⟩ := two_level_ext E
  rw [← Fintype.card_congr f]
  refine ⟨f.symm.trans g,?_⟩
  intro i j e
  have hi : f.symm i = .inl (⟨i,j,e⟩ : L) := f.symm_apply_eq.mpr rfl
  have top : ¬ p j := fun ⟨k,ej⟩ => h.height i j k ⟨e,ej⟩
  have hj : f.symm j = .inr (⟨j,top⟩ : U) := f.symm_apply_eq.mpr rfl
  simp only [Equiv.trans_apply,hi,hj]
  exact hg _ _ e

def accepts (xs : List Bool) : Bool :=
  let d := orderSize xs
  let r := edge (n:=d) xs
  decide (xs.length = bitCost d ∧
    (∃ i j, r i j = true) ∧
    (∀ i j k, ¬ (r i j = true ∧ r j k = true)) ∧
    (∀ i, reach r i d = univ) ∧
    (∃ z : Bool → Fin d, z false ≠ z true ∧
      (∀ b i, marked xs b i = true ↔ i = z b) ∧
      ∀ b y, ¬r (z b) y = true))

def Good (xs : List Bool) : Prop :=
  xs.length = bitCost (orderSize xs) ∧
    ∃ (A : Type) (_ : Fintype A) (R : A → A → Prop) (z : Bool → A),
      Describes xs R z ∧ Instance R z

theorem accepts_iff (xs : List Bool) : accepts xs = true ↔ Good xs := by
  simp only [accepts,decide_eq_true_iff,Good]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨edgeH,height,conn,z,ne,marks,top⟩
    let d := orderSize xs
    let R (i j : Fin d) := edge xs i j = true
    let e := finCongr (Fintype.card_fin d).symm
    refine ⟨Fin d,inferInstance,R,z,⟨(Fintype.card_fin d).symm,e,?_,?_⟩,
      ⟨edgeH,height,?_,ne,top⟩⟩
    · intro i j
      simp only [edge,R,Fintype.card_fin]
      rfl
    · intro b i
      simpa only [marked,Fintype.card_fin] using marks b i
    · intro i j
      apply (reaches _ i j).mp
      rw [conn]
      exact mem_univ _
  · rintro ⟨B,hB,R,z,⟨sz,e,hr,hm⟩,h⟩
    rw [sz]
    refine ⟨?_,?_,?_,e ∘ z,fun eq => h.distinct (e.injective eq),?_,?_⟩
    · obtain ⟨i,j,hij⟩ := h.edge
      exact ⟨e i,e j,(hr i j).mpr hij⟩
    · intro i j k
      obtain ⟨u,rfl⟩ := e.surjective i
      obtain ⟨v,rfl⟩ := e.surjective j
      obtain ⟨w,rfl⟩ := e.surjective k
      exact fun he => h.height u v w ⟨(hr _ _).mp he.1,(hr _ _).mp he.2⟩
    · intro i
      apply eq_univ_of_forall
      intro j
      obtain ⟨u,rfl⟩ := e.surjective i
      obtain ⟨v,rfl⟩ := e.surjective j
      exact (reaches _ _ _).mpr (Graph.connected_map e
        (fun i j => (hr i j).mpr) (h.connected u v))
    · intro b i
      obtain ⟨u,rfl⟩ := e.surjective i
      exact (hm b u).trans e.injective.eq_iff.symm
    · intro b i
      obtain ⟨u,rfl⟩ := e.surjective i
      exact fun hy => h.maximal b u ((hr _ _).mp hy)

open Stream.Matrix Tape in
theorem build_good (a b : Program) (xs : List Bool) : Good (build a b xs) := by
  rw [build_eq]
  obtain ⟨B,hB,R,z,_,desc,_,h⟩ := target a b xs
  exact ⟨length_matrix _ _ _,B,hB,R,z,desc,h.common.edge,h.common.noThree,h.common.connected,
    h.distinct,fun bit => by cases bit; exact h.maximal.1; exact h.maximal.2⟩

#print axioms accepts
#print axioms accepts_iff
#print axioms build_good

end Study003.Domain
