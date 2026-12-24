import Exchange
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [Fintype A] [AddCommGroup A] {r : ℕ}

abbrev Scramble (R A : Type) := R → Equiv.Perm A

def twist (π : Scramble R A) (x : R → A) : R → A := fun i => π i (x i)

namespace Switch
variable {M : LinearHalf R A r} {Tag : Type} (P : Switch M Tag)

def Clash (x y : R → A) := ∃ z ∈ M.words, P.near x z ∧ P.near y z

variable (U : Finset V) (x : V → R → A)
def Clean := ∀ i ∈ U, ∀ j ∈ U, P.Clash (x i) (x j) → i = j

def offset (z : R → A) :=
  if h : ∃ i ∈ U, P.near (x i) z then P.delta (x h.choose) else 0

omit [Fintype A] in
theorem offset_eq (good : P.Clean U x) {i : V} (hi : i ∈ U)
    {z} (hz : z ∈ M.words) (hin : P.near (x i) z) :
    P.offset U x z = P.delta (x i) := by
  unfold offset
  split
  · rename_i h
    obtain ⟨hm,he⟩ := h.choose_spec
    rw [good _ hm _ hi ⟨z,hz,he,hin⟩]
  · rename_i h; exact (h ⟨i,hi,hin⟩).elim

omit [Fintype A] in
theorem offset_same (good : P.Clean U x) {z} (hz : z ∈ M.words)
    {S : Finset R} (hs : S.card = r) :
    P.offset U x (z + M.fill S hs (P.offset U x z)) = P.offset U x z := by
  by_cases h : ∃ i ∈ U, P.near (x i) z
  · obtain ⟨i,hi,hin⟩ := h
    rw [P.offset_eq U x good hi hz hin]
    exact P.offset_eq U x good hi (M.add hz (M.fill_mem _ _ _)) (P.stable _ _ hin _ hs)
  · have E : P.offset U x z = 0 := dif_neg h
    have H : M.fill S hs 0 = 0 :=
      M.eq_on hs (M.fill_mem _ _ _) M.zero (fun i hi => M.fill_on _ hs 0 i hi)
    rw [E,H,add_zero,E]

omit [Fintype A] in
theorem switch_injective (good : P.Clean U x) {S : Finset R} (hs : S.card = r)
    {z w} (hz : z ∈ M.words) (hw : w ∈ M.words)
    (e : ∀ i ∈ S, (z + P.offset U x z) i = (w + P.offset U x w) i) : z = w := by
  have E : z + M.fill S hs (P.offset U x z) = w + M.fill S hs (P.offset U x w) := by
    refine M.eq_on hs (M.add hz (M.fill_mem _ _ _)) (M.add hw (M.fill_mem _ _ _)) ?_
    intro i hi
    simp only [Pi.add_apply, M.fill_on S hs _ i hi]
    exact e _ hi
  have D := congrArg (P.offset U x) E
  rw [P.offset_same U x good hz hs,P.offset_same U x good hw hs] at D
  rw [D] at E
  exact add_right_cancel E

variable (π : Scramble R A)
def changed (z : R → A) : R → A := fun i => (π i).symm ((z + P.offset U x z) i)

omit [Fintype A] in
theorem changed_inj (good : P.Clean U x) {S : Finset R} (hs : S.card = r)
    {z w} (hz : z ∈ M.words) (hw : w ∈ M.words)
    (e : readRows S (P.changed U x π z) = readRows S (P.changed U x π w)) : z = w :=
  P.switch_injective U x good hs hz hw fun i hi =>
    (π i).symm.injective (congrFun e ⟨i,hi⟩)

theorem complete [DecidableEq R] (good : P.Clean U (twist π ∘ x)) :
    ∃ C : HalfCode R A r, ∀ i ∈ U, x i ∈ C.words := by
  let y := twist π ∘ x
  let f := P.changed U y π
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset R)) (n := r) (by rw [card_univ,M.size]; omega)
  have hinj : Set.InjOn f M.words := by
    intro z hz w hw h
    exact P.changed_inj U y π good hs hz hw (congrArg (readRows S) h)
  let W := M.words.image f
  have hW : ∀ T : Finset R, T.card = r →
      Function.Bijective (fun w : ↥W => readRows T w.val) := by
    intro T ht
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b he
      obtain ⟨z,hz,ez⟩ := mem_image.mp a.property
      obtain ⟨w,hw,ew⟩ := mem_image.mp b.property
      change readRows T a.val = readRows T b.val at he
      rw [← ez,← ew] at he
      exact Subtype.ext (ez.symm.trans ((congrArg f (P.changed_inj U y π good ht hz hw he)).trans ew))
    · rw [Fintype.card_coe,show W.card = M.words.card from card_image_of_injOn hinj,
        ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.ofBijective _ (M.half T ht))
  refine ⟨⟨M.size,W,hW⟩,?_⟩
  intro i hi
  obtain ⟨hz,hin⟩ := P.origin (y i)
  apply mem_image.mpr
  refine ⟨_,hz,?_⟩
  funext k
  unfold f changed
  rw [P.offset_eq U y good hi hz hin,sub_add_cancel]
  exact (π k).symm_apply_apply _

end Switch
end Candidate
