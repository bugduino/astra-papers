import Exchange
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [Fintype A] [AddCommGroup A] {r : ℕ}

namespace LinearHalf
variable (M : LinearHalf R A r) {B : Type} [Fintype B]

def col (x : R → B → A) (b : B) : R → A := fun i => x i b

def power (B : Type) [Fintype B] : LinearHalf R (B → A) r where
  size := M.size
  words := univ.filter (fun x => ∀ b : B, col x b ∈ M.words)
  half S hs := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext i b
      have E := M.eq_on hs ((mem_filter.mp x.property).2 b) ((mem_filter.mp y.property).2 b)
        (fun j hj => congrFun (congrFun he ⟨j,hj⟩) b)
      exact congrFun E i
    · intro a
      let F (b : B) := M.fill S hs (fun i => if h : i ∈ S then a ⟨i,h⟩ b else 0)
      refine ⟨⟨fun i b => F b i, mem_filter.mpr ⟨mem_univ _,fun _ => M.fill_mem S hs _⟩⟩,?_⟩
      funext i b
      exact (M.fill_on S hs (fun j => if h : j ∈ S then a ⟨j,h⟩ b else 0) i.val i.property).trans (dif_pos i.property)
  zero := mem_filter.mpr ⟨mem_univ _,fun b => M.zero⟩
  sub hx hy := mem_filter.mpr ⟨mem_univ _,fun b =>
    M.sub ((mem_filter.mp hx).2 b) ((mem_filter.mp hy).2 b)⟩

theorem col_mem {x : R → B → A} (h : x ∈ (M.power B).words) (b : B) :
    col x b ∈ M.words := (mem_filter.mp h).2 b

def defect (S : Finset R) (hs : S.card = r) (x : R → B → A) :=
  x - (M.power B).fill S hs x

def same (x z : R → B → A) : Prop :=
  ∀ b c, col x b - col x c ∈ M.words → col (x-z) b = col (x-z) c

theorem col_fill {S : Finset R} (hs : S.card = r) (x : R → B → A) (b : B) :
    col ((M.power B).fill S hs x) b = M.fill S hs (col x b) := by
  apply M.eq_on hs (M.col_mem ((M.power B).fill_mem _ _ _) b) (M.fill_mem _ _ _)
  intro i hi
  rw [M.fill_on _ hs _ i hi]
  exact congrFun ((M.power B).fill_on _ hs _ i hi) b

theorem col_defect {S : Finset R} (hs : S.card = r) (x : R → B → A) {b c : B}
    (h : col x b - col x c ∈ M.words) :
    col (M.defect S hs x) b = col (M.defect S hs x) c := by
  change col x b - col ((M.power B).fill S hs x) b =
    col x c - col ((M.power B).fill S hs x) c
  rw [col_fill,col_fill,← sub_eq_zero,sub_sub_sub_comm,sub_eq_zero]
  exact (M.fill_diff hs h).symm

theorem defect_col {S : Finset R} (hs : S.card = r) (x : R → B → A) {b c : B}
    (h : col (M.defect S hs x) b = col (M.defect S hs x) c) :
    col x b - col x c ∈ M.words := by
  change col x b - col ((M.power B).fill S hs x) b =
    col x c - col ((M.power B).fill S hs x) c at h
  rw [← sub_eq_zero,sub_sub_sub_comm,sub_eq_zero] at h
  rw [h]
  exact M.sub (M.col_mem ((M.power B).fill_mem _ _ _) _)
    (M.col_mem ((M.power B).fill_mem _ _ _) _)

/-- The only tags used are functions on single-copy columns. -/
abbrev Tags (R A : Type) := (R → A) → (R → A)

def switch (B : Type) [Fintype B] (S : Finset R) (hs : S.card = r) :
    Switch (M.power B) (Tags R A) where
  delta := M.defect S hs
  near := M.same
  origin x := by
    refine ⟨by rw [defect,sub_sub_cancel]; apply fill_mem,?_⟩
    intro b c h
    rw [sub_sub_cancel]
    exact M.col_defect hs x h
  stable x z hz T ht := by
    intro b c h
    rw [← sub_sub]
    change col (x-z) b - col ((M.power B).fill T ht (M.defect S hs x)) b =
      col (x-z) c - col ((M.power B).fill T ht (M.defect S hs x)) c
    rw [hz b c h,col_fill,col_fill,M.col_defect hs x h]
  translate x z u hu hz := by
    intro b c h
    change (col x b + col u b) - (col x c + col u c) ∈ M.words at h
    rw [add_sub_add_comm] at h
    have H := M.sub h (M.sub (M.col_mem hu b) (M.col_mem hu c))
    rw [add_sub_cancel_right] at H
    rw [add_sub_add_right_eq_sub]
    exact hz b c H
  decode x t := fun i b => x i b - t (col (M.defect S hs x) b) i
  cover x z _ hz := by
    let f := col (M.defect S hs x)
    let g := col (x-z)
    let t := Function.extend f g (fun _ => 0)
    have E (b) : t (f b) = g b := by
      unfold t Function.extend
      split
      · rename_i h
        exact hz _ b (M.defect_col hs x h.choose_spec)
      · rename_i h; exact (h ⟨b,rfl⟩).elim
    refine ⟨t,?_⟩
    funext i b
    change x i b - t (f b) i = z i b
    rw [E]
    exact sub_sub_cancel _ _

end LinearHalf
end Candidate
