import Certificates
namespace Astra.Cert
noncomputable section
open Classical Finset CNF
variable {X I B : Type} [Fintype I] [Fintype B] {n t L : ℕ}

def input (i : I) : Wire (I → Bool) := fun x => x i
def Inputs (I : Type) : Pred (I → Bool) := All (fun i : I => Knows (input i))

lemma input_inj : Function.Injective (input (I:=I)) := by
  intro i j h
  have he := congrFun h (fun a => decide (a = i))
  symm
  simpa [input] using he

def mentions (A : Finset (Clause X)) : Finset (Wire X) :=
  A.biUnion fun c => univ.image fun i => (c i).2

lemma mentions_card (A : Finset (Clause X)) : (mentions A).card ≤ 3*A.card := by
  refine card_biUnion_le.trans ?_
  have h (c : Clause X) (_ : c ∈ A) :
      (univ.image fun i => (c i).2).card ≤ 3 := card_image_le.trans (by simp)
  simpa [mul_comm] using sum_le_card_nsmul A (fun c => (univ.image fun i => (c i).2).card) 3 h

lemma number (S : Finset (Wire (I → Bool))) (hn : Fintype.card I + S.card ≤ n)
    (hp : 0 < n) (ix : I ≃ Fin (Fintype.card I)) :
    ∃ p : Wire (I → Bool) → Fin n,
      (∀ i, (p (input i)).val = (ix i).val) ∧
      ∀ e : State (I → Bool), ∃ x : Bits n,
        (∀ i, x (p (input i)) = e (input i)) ∧ ∀ w ∈ S, x (p w) = e w := by
  let idx := Fintype.equivFin S
  let left (i : I) : Fin n := ⟨(ix i).val,by have := (ix i).isLt; omega⟩
  let right (w : S) : Fin n := ⟨Fintype.card I + (idx w).val,by
    have hh := (idx w).isLt
    have := Fintype.card_coe S
    omega⟩
  let p (f : Wire (I → Bool)) :=
    if h : ∃ i, input i = f then left h.choose else
      if h : f ∈ S then right ⟨f,h⟩ else ⟨0,hp⟩
  have hi (i : I) : p (input i) = left i := by
    have h : ∃ j, input j = input i := ⟨i,rfl⟩
    unfold p
    rw [dif_pos h,input_inj h.choose_spec]
  refine ⟨p,fun i => by rw [hi],fun e => ?_⟩
  let x (j : Fin n) :=
    if hj : j.val < Fintype.card I then e (input (ix.symm ⟨j.val,hj⟩)) else
      if hk : j.val - Fintype.card I < Fintype.card S then
        e (idx.symm ⟨_,hk⟩).val else false
  have hx (i : I) : x (p (input i)) = e (input i) := by
    simp [hi,x,left]
  refine ⟨x,hx,fun w hw => ?_⟩
  by_cases h : ∃ i, input i = w
  · obtain ⟨i,rfl⟩ := h
    exact hx i
  · unfold p
    rw [dif_neg h,dif_pos hw]
    simp [x,right]
    intro _
    exact (idx ⟨w,hw⟩).isLt.trans_eq (Fintype.card_coe S)

lemma cnf_of_clauses (A : Finset (Clause (I → Bool))) (hn : Fintype.card I + 3*A.card ≤ n)
    (hp : 0 < n) (ix : I ≃ Fin (Fintype.card I)) (pos : I → Fin n)
    (hpos : ∀ i, (pos i).val = (ix i).val) :
    ∃ F : Formula n A.card, ∀ x : I → Bool,
      (∃ z, Satisfies F z ∧ z ∘ pos = x) ↔ ∃ e, Inputs I x e ∧ Holds A e := by
  letI : DecidableEq (Wire (I → Bool)) := Classical.typeDecidableEq _
  obtain ⟨p,hi,he⟩ := number (mentions A)
    ((Nat.add_le_add_left (mentions_card A) _).trans hn) hp ix
  let q : Fin A.card ≃ A := (finCongr (Fintype.card_coe A).symm).trans (Fintype.equivFin A).symm
  let F : Formula n A.card := fun j i => (((q j).val i).1,p ((q j).val i).2)
  have heq (i) : p (input i) = pos i := Fin.ext ((hi i).trans (hpos i).symm)
  refine ⟨F,fun x => ?_⟩
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z ∘ p,fun i => congrArg z (heq i),fun c hc => ?_⟩
    obtain ⟨j,hj⟩ := q.surjective ⟨c,hc⟩
    obtain ⟨i,hi⟩ := hz j
    refine ⟨i,?_⟩
    simpa [F,hj] using hi
  · rintro ⟨e,hi',he'⟩
    obtain ⟨z,hz,hz'⟩ := he e
    refine ⟨z,fun j => ?_,funext fun i => ?_⟩
    · obtain ⟨i,hv⟩ := he' _ (q j).property
      have hm : ((q j).val i).2 ∈ mentions A := mem_biUnion.mpr
        ⟨_,(q j).property,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
      exact ⟨i,by change z (p _) ≠ _; rw [hz' _ hm]; exact hv⟩
    · rw [Function.comp_apply,← heq,hz]
      exact hi' i

def Signal (f : X → B → Bool) : Pred X := All (fun i : B => Knows (fun x => f x i))

lemma test_output (f : (I → Bool) → B → Bool) (hc : Proves (Inputs I) (Signal f) t)
    (b : B → Bool) :
    ∃ A : Finset (Clause (I → Bool)), A.card ≤ t + Fintype.card B ∧
      ∀ x, (∃ e, Inputs I x e ∧ Holds A e) ↔ f x = b := by
  letI : DecidableEq (Wire (I → Bool)) := Classical.typeDecidableEq _
  obtain ⟨A,ha,hA,hs⟩ := hc
  let r (i : B) : Clause (I → Bool) := fun _ => (!b i,fun x => f x i)
  refine ⟨A ∪ univ.image r,(card_union_le _ _).trans
    (Nat.add_le_add ha (card_image_le.trans (by simp))),fun x => ?_⟩
  constructor
  · rintro ⟨e,hi,he⟩
    obtain ⟨h1,h2⟩ := (holds_union _ _ _).mp he
    funext i
    obtain ⟨j,hj⟩ := h2 (r i) (mem_image_of_mem _ (mem_univ _))
    have hh : e (fun x => f x i) = b i := (by decide : ∀ u v : Bool, u ≠ (!v) → u = v) _ _ hj
    exact (show e (fun x => f x i) = f x i from hs _ _ hi h1 i).symm.trans hh
  · rintro rfl
    refine ⟨ev x,fun _ => rfl,(holds_union _ _ _).mpr ⟨hA x,?_⟩⟩
    intro c h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨0,by simp [ev,r]⟩

#print axioms cnf_of_clauses
#print axioms test_output
end
end Astra.Cert
