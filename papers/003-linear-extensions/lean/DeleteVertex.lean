import Transfers

/-! Count extensions by deleting one maximal vertex. The same
insertion lemma handles a forced last rank and a free isolated vertex. -/
namespace Study003.Orders.Delete
noncomputable section
open Classical Finset
variable {A : Type} [DecidableEq A] {s : Finset A} {x : A}

def restrict (R : A → A → Prop) (s : Finset A) (a b : s) := R a b

def count (R : A → A → Prop) (s : Finset A) :=
  Fintype.card (Ext (restrict R s) s.card)

def joined (h : x ∉ s) : Option s ≃ ↥(insert x s : Finset A) := by
  let f : Option s → ↥(insert x s : Finset A) :=
    fun a => match a with
      | none => ⟨x,mem_insert_self _ _⟩
      | some a => ⟨a,mem_insert_of_mem a.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro (_|a) (_|b) he
    · rfl
    · have e : x = b.val := congrArg Subtype.val he
      exact False.elim (h (e.symm ▸ b.property))
    · have e : a.val = x := congrArg Subtype.val he
      exact False.elim (h (e ▸ a.property))
    · have e : a.val = b.val := congrArg (fun u : ↥(insert x s : Finset A) => u.val) he
      exact congrArg some (Subtype.ext e)
  · rintro ⟨a,ha⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨a,ha⟩,rfl⟩

variable (R : A → A → Prop) (h : x ∉ s)
  (P : Fin (s.card+1) → Prop)
  (maximal : ∀ a ∈ insert x s, ¬ R x a)
  (admitRank : ∀ j, P j → ∀ a ∈ s, R a x → j = Fin.last _)

include maximal admitRank in
theorem insert_count :
    Fintype.card {e : Ext (restrict R (insert x s)) (s.card+1) // P (e.val (joined h none))} =
    count R s * Fintype.card {j // P j} := by
  let f (z : Ext (restrict R s) s.card × {j // P j}) :
      {e : Ext (restrict R (insert x s)) (s.card+1) // P (e.val (joined h none))} := by
    refine ⟨⟨(joined h).symm.trans (insertAt z.1.val z.2.val),?_⟩,?_⟩
    · intro a b
      obtain ⟨a,rfl⟩ := (joined h).surjective a
      obtain ⟨b,rfl⟩ := (joined h).surjective b
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      rintro hab
      cases a with
      | none => exact False.elim (maximal _ (joined h b).property hab)
      | some a =>
        cases b with
        | none =>
          rw [at_some,at_none,admitRank _ z.2.property a a.property hab]
          rw [Fin.succAbove_last_apply]; exact Fin.castSucc_lt_last _
        | some b =>
          rw [at_some,at_some,Fin.succAbove_lt_succAbove_iff]
          exact z.1.property a b hab
    · simp only [Equiv.trans_apply,Equiv.symm_apply_apply,at_none]
      exact z.2.property
  have E (z) (i) : (f z).val.val (joined h i) = insertAt z.1.val z.2.val i := by
    simp [f]
  have bi : Function.Bijective f := by
    constructor
    · rintro ⟨e,j⟩ ⟨d,k⟩ eq
      have ex (i) := congrArg (fun t => t.val.val (joined h i)) eq
      have jk : j = k := Subtype.ext (by simpa only [E,at_none] using ex none)
      subst k
      refine Prod.ext (Subtype.ext (Equiv.ext fun a => ?_)) rfl
      simpa only [E,at_some,Fin.succAbove_right_inj] using ex (some a)
    · rintro ⟨⟨g,hg⟩,hp⟩
      obtain ⟨e,he⟩ := decompose ((joined h).trans g)
      let j := g (joined h none)
      have H (i) : insertAt e j i = g (joined h i) := DFunLike.congr_fun he i
      have ord : ∀ a b, restrict R s a b → e a < e b := by
        intro a b hab
        have L := hg (joined h (some a)) (joined h (some b)) hab
        rwa [← H,← H,at_some,at_some,Fin.succAbove_lt_succAbove_iff] at L
      refine ⟨(⟨e,ord⟩,⟨j,hp⟩),Subtype.ext (Subtype.ext (Equiv.ext fun a => ?_))⟩
      obtain ⟨i,rfl⟩ := (joined h).surjective a
      exact (E _ i).trans (H i)
  rw [← Fintype.card_congr (Equiv.ofBijective f bi), Fintype.card_prod]
  rfl

theorem free_count (h : x ∉ s) (out : ∀ a ∈ insert x s, ¬ R x a)
    (inn : ∀ a ∈ s, ¬ R a x) :
    count R (insert x s) = count R s * (s.card+1) := by
  have H := insert_count R h (fun _ => True) out
    (fun _ _ a ha e => False.elim (inn a ha e))
  rw [Fintype.card_subtype_true,Fintype.card_subtype_true,Fintype.card_fin] at H
  unfold count
  rw [card_insert_of_not_mem h]
  exact H

def finalRank (s : Finset A) (a : s) (k : ℕ) :=
  Fintype.card {e : Ext (restrict R s) k // (e.val a).val + 1 = k}

theorem last_count (h : x ∉ s) (out : ∀ a ∈ insert x s, ¬ R x a) :
    finalRank R (insert x s) (joined h none) (insert x s : Finset A).card = count R s := by
  have pred : (fun i : Fin (s.card+1) => i.val+1 = s.card+1) =
      (fun i => i = Fin.last s.card) := by
    funext i
    simp [Fin.ext_iff]
  have H := insert_count R h (fun i => i.val+1 = s.card+1) out
    (fun j e _ _ _ => Fin.ext (Nat.succ.inj e))
  have C : Fintype.card {i : Fin (s.card+1) // i.val+1 = s.card+1} = 1 := by
    simpa only [Fintype.card_subtype,pred] using Fintype.card_subtype_eq (Fin.last s.card)
  have J : Fintype.card {i : Fin (s.card+1) // (fun k : Fin (s.card+1) => k.val+1 = s.card+1) i} = 1 := C
  simp only [Fintype.card_subtype] at J H
  rw [J,mul_one] at H
  rw [card_insert_of_not_mem h]
  simpa only [finalRank,Fintype.card_subtype] using H

def ending (s : Finset A) (x : A) :=
  if h : x ∈ s then finalRank R s ⟨x,h⟩ s.card else 0

theorem ending_max (hx : x ∈ s) (out : ∀ a ∈ s, ¬ R x a) :
    ending R s x = count R (s.erase x) := by
  have H (t : Finset A) (h : x ∉ t) (o : ∀ a ∈ insert x t, ¬ R x a) :
      ending R (insert x t) x = count R t := by
    rw [ending,dif_pos (mem_insert_self _ _)]
    exact last_count R h o
  have h := H (s.erase x) (not_mem_erase _ _) (by rwa [insert_erase hx])
  rwa [insert_erase hx] at h

theorem ending_zero {y : A} (hy : y ∈ s) (e : R x y) :
    ending R s x = 0 := by
  unfold ending
  split
  next hx =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun z => ?_⟩
    have H := z.val.property ⟨x,hx⟩ ⟨y,hy⟩ e
    have L := z.property
    have B := (z.val.val ⟨y,hy⟩).isLt
    rw [Fin.lt_def] at H
    omega
  next => rfl

theorem partition_last (hs : s.Nonempty) :
    count R s = ∑ x ∈ s, ending R s x := by
  have E (a : s) : ending R s a.val =
      ∑ e : Ext (restrict R s) s.card, if (e.val a).val + 1 = s.card then 1 else 0 := by
    rw [ending,dif_pos a.property,finalRank,Fintype.card_subtype]
    simp [Finset.sum_boole]
  rw [← sum_attach]
  simp_rw [E]
  rw [sum_comm]
  have H (e : Ext (restrict R s) s.card) :
      (∑ a ∈ s.attach, if (e.val a).val + 1 = s.card then 1 else (0:ℕ)) = 1 := by
    let j : Fin s.card := ⟨s.card-1, by have := card_pos.mpr hs; omega⟩
    rw [sum_eq_single (e.val.symm j)]
    · rw [Equiv.apply_symm_apply,if_pos]
      have := card_pos.mpr hs
      exact Nat.sub_add_cancel this
    · intro a _ ne
      apply if_neg
      intro q
      apply ne
      apply e.val.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (by dsimp [j]; omega)
    · simp
  simp only [H,sum_const,card_univ,smul_eq_mul,mul_one,count]

end
end Study003.Orders.Delete
