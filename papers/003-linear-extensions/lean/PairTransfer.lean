import PairLayout

/-! On outputs of the reduction, the two full matrices are the two
leaf orders. They preserve all height, degree and connectivity bounds. -/
namespace Study003.Paired
open Representation Uniform Orders Graph Language Stacks Tape Stream.Matrix
variable {A : Type} [Fintype A] {R : A → A → Prop} {z : Bool → A} {xs : Bits}

theorem matrix_iso (hd : Describes xs R z) :
    ∃ e : Option A ≃ Fin (orderSize (both xs)),
      ∀ b i j, rel (both xs) b (e i) (e j) ↔ leaf R (z b) i j := by
  obtain ⟨hs,e,hr,hm⟩ := hd
  have H : orderSize (both xs) = orderSize xs + 1 := (size_both _ _).1
  unfold rel
  rw [H]
  simp only [inserted]
  rw [hs]
  refine ⟨(Equiv.optionCongr e).trans (finSuccEquiv _).symm,?_⟩
  rintro b (_|i) (_|j) <;> simp only [Equiv.trans_apply,Equiv.optionCongr_apply,
    Option.map_none,Option.map_some,finSuccEquiv_symm_none,finSuccEquiv_symm_some,leaf]
  · exact iff_of_false (by change false = true → False; decide) id
  · exact (hm b j).trans eq_comm
  · exact iff_of_false (by change false = true → False; decide) id
  · exact hr i j

theorem copy_order (hd : Describes xs R z) (b : Bool)
    (ht : HeightTwo (leaf R (z b))) :
    HeightTwo (rel (both xs) b) ∧
    extensions (rel (both xs) b) = extensions (leaf R (z b)) := by
  obtain ⟨e,h⟩ := matrix_iso hd
  specialize h b
  refine ⟨transfer_shape e (fun i j => (h i j).symm) ht,?_⟩
  unfold extensions
  rw [← Fintype.card_congr e]
  exact Uniform.transport _ _ e h _

theorem preserve {k : ℕ} {eq gt : Prop} (h : Target xs k eq gt) :
    legal (both xs) ∧ (∀ b, HeightTwo (rel (both xs) b)) ∧
      (yes .tie (both xs) ↔ eq) ∧ (yes .greater (both xs) ↔ gt) := by
  obtain ⟨V,inst,r,u,_,hd,_,ex⟩ := h
  have L := copy_order hd false ex.left
  have R := copy_order hd true ex.right
  have shape (b : Bool) : HeightTwo (rel (both xs) b) := by
    cases b
    · exact L.1
    · exact R.1
  have valid : legal (both xs) := by
    refine ⟨?_,fun b => ⟨(shape b).irrefl,(shape b).trans⟩⟩
    rw [both,(size_both _ _).1,(size_both _ _).2]
  refine ⟨valid,shape,?_,?_⟩
  · rw [yes,and_iff_right valid,R.2,L.2]
    exact ex.leafEq
  · rw [yes,and_iff_right valid,R.2,L.2]
    exact ex.leafGT

def paired (a b : Program) (u : Bits) := both (build a b u)

private theorem compose_writer {f : Bits → Bits} (h : Fast f) :
    Feed.Writes (fun x => both (f x)) := Feed.writer (h.trans both_fast)

theorem write_pair {a b : Program} (h : Layout.Raw a b) :
    Feed.Writes (paired a b) := compose_writer (f:=build a b) (Layout.fast_matrix h.access)

theorem from_source {m : Mode} {L : Bits → Prop} (h : source m L) :
    ∃ a b : Program, ∃ d : ℕ → ℕ, Poly d ∧
      (∀ u, (paired a b u).length ≤ d u.length ∧ legal (paired a b u) ∧
        (∀ j, HeightTwo (rel (paired a b u) j)) ∧ (L u ↔ yes m (paired a b u))) ∧
      (Layout.Raw a b → Feed.Writes (paired a b)) := by
  obtain ⟨a,b,_,hp,f⟩ := Language.reductions h
  let v (k : ℕ) := bitCost (a.family.vertices b.family k)+1
  have B : Poly v := hp.add (.const 1)
  refine ⟨a,b,fun k => amount (v k),(B.add (.const 1)).add ((B.mul B).add (B.mul B)),
    fun u => ?_,write_pair⟩
  obtain ⟨_,bound,target,_,e⟩ := f u
  obtain ⟨ok,ht,eq,gt⟩ := preserve target
  refine ⟨?_,ok,ht,?_⟩
  · have H : orderSize (build a b u)+1 ≤ v u.length :=
      Nat.succ_le_succ ((orderSize_le _).trans bound)
    rw [paired,both,(size_both _ _).2]
    exact Nat.add_le_add (Nat.succ_le_succ H) (Nat.add_le_add (Nat.mul_le_mul H H) (Nat.mul_le_mul H H))
  · have H := (e .leaf).trans (Language.reduce a b u .leaf m)
    cases m
    · exact H.trans eq.symm
    · exact H.trans gt.symm

theorem reduction {m : Mode} {L : Bits → Prop} (h : balanced m L) :
    ∃ a b : Program, ∃ d : ℕ → ℕ, Poly d ∧
      (∀ u, (paired a b u).length ≤ d u.length ∧ legal (paired a b u) ∧
        (∀ j, HeightTwo (rel (paired a b u) j)) ∧ (L u ↔ yes m (paired a b u))) ∧
      (Layout.Raw a b → Feed.Writes (paired a b)) :=
  from_source (to_source h)

#print axioms matrix_iso
#print axioms from_source
#print axioms reduction

end Study003.Paired
