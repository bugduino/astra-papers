import Exchange
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [Fintype A] [DecidableEq A] [AddCommGroup A] {r : ℕ}

def Separates (r : ℕ) (x : V → R → A) : Prop :=
  ∀ S : Finset R, S.card = r → ∀ i j, (∀ a ∈ S, x i a = x j a) → i = j

def agree (x : V → R → A) (i j : V) : Finset R := univ.filter (fun a => x i a = x j a)

def groupAt [DecidableEq R] [Fintype V] [DecidableEq V] (x : V → R → A) (i : V) (S : Finset R) :
    Finset V := univ.filter (fun j => j ≠ i ∧ agree x i j = S)

omit [Fintype A] [AddCommGroup A] in
theorem agree_small {x : V → R → A} (h : Separates r x) {i j : V} (hne : j ≠ i) :
    (agree x i j).card < r := by
  by_contra! hbig
  obtain ⟨S,hs,sz⟩ := exists_subset_card_eq hbig
  exact hne (h S sz i j (fun a ha => (mem_filter.mp (hs ha)).2)).symm

omit [Fintype A] in
theorem offsets [DecidableEq R] [Fintype V] [DecidableEq V] (M : LinearHalf R A r)
    {x : V → R → A} (h : Separates r x) (i : V) (S : Finset R) (non : (groupAt x i S).Nonempty) :
    ∃ u : ↥(groupAt x i S) → R → A, Function.Injective u ∧
      (∀ j, u j ∈ M.words) ∧ ∀ j a, a ∈ S → u j a = 0 := by
  obtain ⟨j,hj⟩ := non
  have H := (mem_filter.mp hj).2
  have lt := agree_small h H.1
  rw [H.2] at lt
  obtain ⟨T,st,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) lt.le
    (by rw [card_univ,M.size]; omega)
  let u := fun j : ↥(groupAt x i S) => M.fill T ht (x j.val - x i)
  refine ⟨u,?_,fun _ => M.fill_mem _ _ _,?_⟩
  · intro j k e
    apply Subtype.ext
    apply h T ht
    intro a ha
    have := congrFun e a
    simp only [u,M.fill_on T ht _ a ha, Pi.sub_apply] at this
    exact sub_left_inj.mp this
  · intro k a ha
    have Hk := (mem_filter.mp k.property).2.2
    have hv : a ∈ agree x i k.val := Hk.symm ▸ ha
    rw [show u k a = _ from M.fill_on _ ht _ a (st ha),Pi.sub_apply,
      (mem_filter.mp hv).2,sub_self]

end Candidate
