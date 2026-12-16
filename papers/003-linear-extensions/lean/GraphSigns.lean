import Readout

/-!
The actual allocated rows have the correct orbit sums. The same template
works independently of the size and literal signs of the input.
-/
namespace Study003.Graph.Alloc
noncomputable section
open Classical Study003.Link
variable {ι : Type} {bs : List (Block ι)}

def code (bs : List (Block ι)) : U bs → Fin 8
  | .inl (_,false) => 1
  | .inl (_,true) => 7
  | .inr (_,false) => 3
  | .inr (_,true) => 5

theorem separate (a : I bs → Bool) :
    template (code bs) (flipPerm a (Z bs false)) ≠
    template (code bs) (flipPerm a (Z bs true)) := by
  have h (i : I bs) :
      template (code bs) (flipPerm a (named bs i false)) ≠
      template (code bs) (flipPerm a (named bs i true)) := by
    cases e : a i <;> norm_num [template,code,flipPerm,flipAt,named,e,Fin.coe_ofNat_eq_mod]
  unfold Z path
  split <;> exact h _

theorem named_property (Q : Pair → Prop) (z : U bs → ℝ)
    (h : ∀ i, Q (pairAt z (named bs i))) :
    (∀ i, Q (pairs z (T bs) i)) ∧ (∀ i, Q (pairs z (P bs) i)) ∧
    Q (pairAt z (S bs)) ∧ Q (pairAt z (Z bs)) ∧
    (∀ i, Q (pairAt z (aux bs i))) := by
  have hp (n) : Q (pairAt z (path bs n)) := by unfold path; split <;> apply h
  refine ⟨fun _ => h _, fun _ => hp _, hp _,hp _,?_⟩
  intro i
  unfold aux
  split
  · apply h
  · apply hp

theorem commands_good (z : U bs → ℝ) (hz : ∀ u, 0 < z u ∧ z u < 1)
    (ha : ∀ i, Good (pairAt z (aux bs i))) (cs : List (Cmd (U bs) ι))
    (r : ℕ) (ok : Sequential bs r cs) :
    ∀ x ∈ cs.map (Cmd.item z), match x with
      | .entry r q _ => 0 < r ∧ 0 < q
      | .aux r q A _ => 0 < r ∧ 0 < q ∧ Good A := by
  induction cs generalizing r with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.forall_mem_cons]
    cases c with
    | entry v w i => exact ⟨⟨(hz v).1,(hz w).1⟩,ih r ok.2⟩
    | aux v w A xs =>
      obtain ⟨_,rfl,ok⟩ := ok
      exact ⟨⟨(hz v).1,(hz w).1,ha _⟩,ih (r+1) ok⟩

theorem commands_box
    (ht : ∀ i, InBox (pairs (template (code bs)) (T bs) i))
    (ha : ∀ i, InBox (pairAt (template (code bs)) (aux bs i)))
    (cs : List (Cmd (U bs) ι)) (r : ℕ) (ok : Sequential bs r cs) :
    ∀ x ∈ cs.map (Cmd.item (template (code bs))),
      x.inBox (pairs (template (code bs)) (T bs)) := by
  induction cs generalizing r with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.forall_mem_cons]
    cases c with
    | entry v w i =>
      obtain ⟨⟨j,rfl,rfl⟩,ok⟩ := ok
      refine ⟨⟨ht i,?_⟩,ih r ok⟩
      norm_num [Kind.inBox,template,code,Fin.coe_ofNat_eq_mod]
    | aux v w A xs =>
      obtain ⟨⟨j,rfl,rfl⟩,rfl,ok⟩ := ok
      refine ⟨⟨ha r,?_⟩,ih (r+1) ok⟩
      norm_num [Kind.inBox,template,code,Fin.coe_ofNat_eq_mod]

theorem actual_evidence [Fintype ι] (bs : List (Block ι)) (s : ι) (t : Test) :
    letI : DecidableEq (I bs) := Classical.typeDecidableEq _
    Evidence flipPerm t (graph bs s) (Z bs false) (Z bs true) (gap s bs) (code bs) := by
  letI : DecidableEq (I bs) := Classical.typeDecidableEq _
  apply evidence_of_sorted
  · exact separate
  · intro z _ hz ord
    obtain ⟨ht,hp,hs,hz',ha⟩ := named_property Good z
      (fun i => ⟨(hz _).1,ord i,(hz _).2⟩)
    have h : GoodPath (pairAt z (S bs)) (schedule (pairs z (T bs)) s
        (pairs z (P bs)) (pairAt z (Z bs)) ((jobs bs).map (Job.block z))) := by
      rw [schedule,← job_items]
      exact good_steps _ _ _ _ ht hp hz' _ hs 0 _ (commands_good z hz ha _ _ (sequence bs))
    rw [all_choices bs z t s (fun u => (hz u).2.le),orientation_sum t h,jobs_gap]
    exact ⟨_,(factor_criterion t h).1,rfl⟩
  · let f := template (code bs)
    have hf : ∀ u, f u ≤ 1 := by
      rintro (⟨j,b⟩ | ⟨j,b⟩) <;> cases b <;> norm_num [f,template,code,Fin.coe_ofNat_eq_mod]
    obtain ⟨ht,hp,hs,hz,ha⟩ := named_property InBox f (by
      intro i
      norm_num [InBox,pairAt,named,f,template,code,Fin.coe_ofNat_eq_mod])
    have h : BoxPath (pairAt f (S bs)) (schedule (pairs f (T bs)) s
        (pairs f (P bs)) (pairAt f (Z bs)) ((jobs bs).map (Job.block f))) := by
      rw [schedule,← job_items]
      exact box_of_items hs hz hp (ht s) (commands_box ht ha _ _ (sequence bs))
    rw [all_choices bs f t s hf,orientation_sum t h.valid.1,jobs_gap]
    exact ⟨_,factor_in_box t h,rfl⟩

#print axioms actual_evidence

end
end Study003.Graph.Alloc
