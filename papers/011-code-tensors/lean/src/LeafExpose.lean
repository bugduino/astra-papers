import LeafPlan
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}

def signal (C : HalfCode R A r) (x : ↥C.words × (∀ i, S i)) (j : Σ i, I i) :=
  (F j.1).read (((F j.1).atHeight 0).send (x.1.val j.1) (x.2 j.1)) j.2

omit [DecidableEq R] [DecidableEq A] in
theorem signal_inj (C : HalfCode R A r) : Function.Injective (signal F C) := by
  intro x y he
  have E (i : R) := ((F i).atHeight 0).disjoint (x.1.val i) (y.1.val i)
    (x.2 i) (y.2 i) ((F i).inj (funext fun j => congrFun he ⟨i,j⟩))
  exact Prod.ext (Subtype.ext (funext fun i => (E i).1)) (funext fun i => (E i).2)

def levels (V : Finset (Σ i, I i)) (i : R) (j : I i) : ℝ :=
  if (⟨i,j⟩ : Σ i, I i) ∈ V then 1 else 0

def atSet (V : Finset (Σ i, I i)) (i : R) := (F i).atHeight (levels V i)

omit [DecidableEq A] in
theorem read_iff (C : HalfCode R A r) (V : Finset (Σ i, I i)) (x y : ↥C.words × (∀ i, S i)) :
    observe (atSet F V) C 1 x = observe (atSet F V) C 1 y ↔
      readRows V (signal F C x) = readRows V (signal F C y) := by
  have H (i : R) :
      observe (atSet F V) C 1 x i = observe (atSet F V) C 1 y i ↔
      ∀ j, (⟨i,j⟩ : Σ i, I i) ∈ V → signal F C x ⟨i,j⟩ = signal F C y ⟨i,j⟩ := by
    change ((F i).atHeight (levels V i)).proj 1
        (((F i).atHeight (levels V i)).send (x.1.val i) (x.2 i)) =
      ((F i).atHeight (levels V i)).proj 1
        (((F i).atHeight (levels V i)).send (y.1.val i) (y.2 i)) ↔ _
    rw [(F i).projects,(F i).independent (levels V i) 0]
    apply forall_congr'
    intro j
    by_cases hj : (⟨i,j⟩ : Σ i, I i) ∈ V <;> simp [levels,signal,hj]
  constructor
  · intro E
    funext j
    exact (H j.val.1).mp (congrFun E _) j.val.2 j.property
  · intro E
    funext i
    exact (H i).mpr (fun j hj => congrFun E ⟨⟨i,j⟩,hj⟩)

theorem any_set (V : Finset (Σ i, I i)) (r : ℕ) :
    ∃ n : ℕ, ∀ C : HalfCode R A r, ∀ x,
      countAt (fun z => readRows V (signal F C z)) x = Fintype.card A ^ n := by
  obtain ⟨n,hn⟩ := prefix_power (atSet F V) (fun i => (F i).whole _) 1 r
  refine ⟨n,?_⟩
  intro C x
  rw [← hn C x]
  unfold countAt
  congr 1
  ext y
  simp only [mem_filter,read_iff]

end Plan
end Candidate.Row
