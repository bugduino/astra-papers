import Parse
import AllLengths
namespace Astra.CNF
noncomputable section
open Classical Finset
variable {L n c M m : ℕ}

abbrev Fix (L : ℕ) := Fin L ⊕ Fin 1
def pins (h : 5*L+1 ≤ M) : Fix L → Fin M :=
  Sum.elim (fun i => ⟨i.val,by omega⟩) (fun _ => ⟨5*L,by omega⟩)
def assignment (h : 5*L+1 ≤ M) (i : Fin (4*L)) : Fin M := ⟨L+i.val,by omega⟩
def lock (q : Bits L) : Fix L → Bool := Sum.elim q (fun _ => true)

def flagTest (h : 5*L+1 ≤ M) (x : Bits M) : Prop :=
  x = (fun _ => false) ∨
    (x (pins h (.inr 0)) = true ∧ (∀ i : Fin M, 5*L < i.val → x i = false) ∧
     parse (fun i => x (pins h (.inl i))) (x ∘ assignment h))

def flagged (L : ℕ) : Finset (V (Fin (5*L+1))) :=
  (univ.filter (flagTest (L:=L) le_rfl)).image word

lemma binary_flagged (L : ℕ) : Binary (flagged L) := by
  intro z hz i
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  simp [word]

def fill (q : Bits L) (x : Bits (4*L)) (M : ℕ) : Bits M := fun i =>
  if h : i.val < L then q ⟨_,h⟩ else
    if h : i.val-L < 4*L then x ⟨_,h⟩ else decide (i.val = 5*L)

lemma filled (h : 5*L+1 ≤ M) (q : Bits L) (x : Bits (4*L)) :
    fill q x M ∘ pins h = lock q ∧ fill q x M ∘ assignment h = x ∧
    ∀ i : Fin M, 5*L < i.val → fill q x M i = false := by
  refine ⟨?_,?_,?_⟩
  · funext i
    cases i with
    | inl i => simp [fill,pins,lock]
    | inr i => simp [fill,pins,lock,show ¬5*L < L by omega,show ¬5*L-L < 4*L by omega]
  · funext i
    simp [fill,assignment]
  · intro i hi
    simp [fill,show ¬i.val < L by omega,show ¬i.val-L < 4*L by omega,ne_of_gt hi]

lemma flag_locked (h : 5*L+1 ≤ M) (q : Bits L) (z : Bits M) (hz : z ∘ pins h = lock q) :
    flagTest h z ↔ (∀ i : Fin M, 5*L < i.val → z i = false) ∧ parse q (z ∘ assignment h) := by
  have hf : z (pins h (.inr 0)) = true := congrFun hz (.inr 0)
  have he : (fun i : Fin L => z (pins h (.inl i))) = q := funext (fun i => congrFun hz (.inl i))
  have hn : z ≠ (fun _ => false) := by intro heq; rw [heq] at hf; contradiction
  simp only [flagTest,hn,hf,he,false_or,true_and]

def pad (h : n ≤ m) (x : Bits n) : Bits m := fun i =>
  if hi : i.val < n then x ⟨_,hi⟩ else false

lemma pad_spec (h : n ≤ m) (x : Bits n) : pad h x ∘ Fin.castLE h = x := by
  funext i
  simp [pad]

theorem formula_face (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (z : V (Fin n)) :
    z ∈ project (assignment (L:=L) le_rfl ∘ Fin.castLE hn)
      (pinned (flagged L) (pins (L:=L) le_rfl) (lock (encode F hn hc))) ↔
      ∃ x, Satisfies F x ∧ z = word x := by
  let q := encode F hn hc
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hk⟩ := mem_filter.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have hh := ((flag_locked (L:=L) le_rfl q x (word_inj hk)).mp (mem_filter.mp hx).2).2
    exact ⟨_,(parse_encode F hn hc _).mp hh,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    let a := pad hn x
    let b := fill q a (5*L+1)
    obtain ⟨hs,ha,ht⟩ := filled (L:=L) le_rfl q a
    have hv : flagTest (L:=L) le_rfl b := by
      refine (flag_locked _ q b hs).mpr ⟨ht,?_⟩
      change parse (encode F hn hc) (fill q a _ ∘ _)
      rw [ha,parse_encode,pad_spec]
      exact hx
    refine mem_image.mpr ⟨word b,mem_filter.mpr ⟨mem_image.mpr ⟨b,mem_filter.mpr
      ⟨mem_univ _,hv⟩,rfl⟩,congrArg word hs⟩,?_⟩
    have he : b ∘ (assignment (L:=L) le_rfl ∘ Fin.castLE hn) = x :=
      (congrArg (fun y => y ∘ Fin.castLE hn) ha).trans (pad_spec hn x)
    exact congrArg word he

#print axioms formula_face
end
end Astra.CNF
