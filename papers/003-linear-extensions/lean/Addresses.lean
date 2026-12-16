import Allocation

/-!
Verification of the concrete address allocation. Each slot appears once:
one start and one final pair, intermediate pairs in route order, auxiliaries
in clause order, one variable pair per index and two cutoffs per list.
-/
namespace Study003.Graph.Alloc
noncomputable section
open Classical
open Study003.Link
open Study003.Compiler

variable {ι : Type}

private def run (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | n,k+1 => g n + run g (n+1) k

private theorem run_eq (g : ℕ → ℕ) (n k : ℕ) :
    run g n k = ∑ i ∈ Finset.range k, g (n+i) := by
  induction k generalizing n with
  | zero => simp [run]
  | succ k ih =>
    rw [run, ih, Finset.sum_range_succ', Nat.add_zero, Nat.add_comm (g n)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_assoc,Nat.add_comm 1 i]

private theorem run_zero (g : ℕ → ℕ) (k : ℕ) : run g 0 k = ∑ i : Fin k, g i.val := by
  rw [run_eq,Fin.sum_univ_eq_sum_range]
  simp

private theorem assign_slots (bs xs : List (Block ι)) (j a : ℕ) (u : U bs) :
    ((assign bs j a xs).map (Job.cutSlots u)).sum =
      run (fun i => ports u (cut bs i)) j xs.length ∧
    ((assign bs j a xs).map (Job.auxSlots u)).sum =
      run (fun i => ports u (aux bs i)) a (aCount xs) := by
  induction xs generalizing j a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    obtain ⟨hc,ha⟩ := ih (j+1) (a + auxLen b)
    rw [assign,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,hc,ha,List.length_cons,run]
    refine ⟨rfl,?_⟩
    have he : aCount (b :: xs) = aCount xs + auxLen b := Nat.add_comm _ _
    rw [he]
    obtain ⟨r,q,row⟩ := b
    cases row <;> simp only [place,auxLen,Job.auxSlots,run,Nat.add_assoc]

private theorem dest_slots (bs : List (Block ι)) (s : ι) (u : U bs) (n : ℕ)
    (cs : List (Cmd (U bs) ι)) :
    destinations u (arcs (T bs) s (P bs) (Z bs) n cs) =
      run (fun i => ports u (P bs i)) n (2 * cs.length + auxCount cs) +
        ports u (Z bs) := by
  induction cs generalizing n with
  | nil => simp [destinations,arcs,auxCount,run]
  | cons c cs ih =>
    cases c with
    | entry r q i =>
      have he : 2 * (Cmd.entry r q i :: cs).length + auxCount (Cmd.entry r q i :: cs) =
          2 * cs.length + auxCount cs + 2 := by rw [List.length_cons,auxCount]; omega
      rw [he]
      have h := ih (n+2)
      simp only [destinations,arcs,List.map_cons,List.sum_cons,run,Nat.add_assoc,Nat.reduceAdd] at h ⊢
      omega
    | aux r q A xs =>
      have he : 2 * (Cmd.aux r q A xs :: cs).length + auxCount (Cmd.aux r q A xs :: cs) =
          2 * cs.length + auxCount cs + 3 := by rw [List.length_cons,auxCount]; omega
      rw [he]
      have h := ih (n+3)
      simp only [destinations,arcs,List.map_cons,List.sum_cons,run,Nat.add_assoc,Nat.reduceAdd] at h ⊢
      omega

private theorem path_slots (bs : List (Block ι)) (s : ι) (u : U bs) :
    ports u (S bs) + destinations u (arcs (T bs) s (P bs) (Z bs) 0 (commands bs)) =
      ∑ i : Fin (pCount bs + 2), ports u (named bs (.inr (.inr i))) := by
  rw [dest_slots, commands_path, run_eq, ← Nat.add_assoc]
  have hs : (∑ i : Fin (pCount bs + 2), ports u (named bs (.inr (.inr i)))) =
      ∑ i : Fin (pCount bs + 2), ports u (path bs i.val) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [path,i.isLt]
  rw [hs,Fin.sum_univ_eq_sum_range (fun i => ports u (path bs i)),
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.zero_add,P,S,Z,Nat.add_comm]

private theorem other_slots (bs : List (Block ι)) (u : U bs) :
    ((jobs bs).map (Job.cutSlots u)).sum =
      (∑ i : Fin bs.length, ports u (fun b => .inr (i,b))) ∧
    ((jobs bs).map (Job.auxSlots u)).sum =
      (∑ i : Fin (aCount bs), ports u (named bs (.inr (.inl i)))) := by
  obtain ⟨hc,ha⟩ := assign_slots bs bs 0 0 u
  rw [jobs,hc,ha,run_zero,run_zero]
  constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [cut,aux,i.isLt]

private theorem total [Fintype ι] (bs : List (Block ι)) (u : U bs) :
    varSlots u (T bs) + ((∑ i : Fin (aCount bs), ports u (named bs (.inr (.inl i)))) +
      ∑ i : Fin (pCount bs + 2), ports u (named bs (.inr (.inr i)))) +
      (∑ i : Fin bs.length, ports u (fun b => .inr (i,b))) = 1 := by
  have h : (∑ x : U bs, hit u x) = 1 := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp [hit]
    · intro x _ hne
      exact if_neg hne
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  have he (A : Ports (U bs)) : ports u A = hit u (A true) + hit u (A false) := Nat.add_comm _ _
  simp only [varSlots,he,T,named]
  exact h

theorem complete [Fintype ι] (bs : List (Block ι)) (s : ι) :
    Complete (S bs) (T bs) s (P bs) (Z bs) (jobs bs) := by
  intro u
  change ports u (S bs) + destinations u (arcs (T bs) s (P bs) (Z bs) 0 (commands bs)) +
    ((jobs bs).map (Job.cutSlots u)).sum + ((jobs bs).map (Job.auxSlots u)).sum +
    varSlots u (T bs) = 1
  obtain ⟨hc,ha⟩ := other_slots bs u
  rw [path_slots,hc,ha]
  have h := total bs u
  omega

theorem fresh [Fintype ι] (bs : List (Block ι)) (s : ι) :
    Fresh (S bs) (T bs) s (P bs) (Z bs) (jobs bs) := (complete bs s).fresh

theorem exhaustive [Fintype ι] {bs : List (Block ι)} (hn : Normal bs) (s : ι) :
    Exhaustive (S bs) (arcs (T bs) s (P bs) (Z bs) 0 (commands bs)) :=
  (complete bs s).exhaustive (jobs_normal hn (fun _ => 0))

theorem covered [Fintype ι] {bs : List (Block ι)} (hn : Normal bs) (s : ι) :
    ∀ u, ∃ a, Rel (graph bs s) a u :=
  build_covered (js := jobs bs) (exhaustive hn s)

theorem connected [Fintype ι] {bs : List (Block ι)} (hn : Normal bs) (s : ι) :
    ∀ x y, Relation.EqvGen (Orders.twoLevels (Rel (graph bs s))) x y :=
  build_connected (js := jobs bs) (exhaustive hn s)

theorem short (bs : List (Block ι)) (s : ι) : Short (graph bs s) :=
  short_build _ _ _ _ _ _

theorem height (bs : List (Block ι)) (s : ι) :
    (∃ x y, Orders.twoLevels (Rel (graph bs s)) x y) ∧
    (∀ x y z, ¬ (Orders.twoLevels (Rel (graph bs s)) x y ∧
      Orders.twoLevels (Rel (graph bs s)) y z)) := exact_height _ _ _ _ _ _

theorem upper [Fintype ι] {bs : List (Block ι)} (hn : Normal bs) (s : ι) (u : U bs) :
    (Finset.univ.filter (fun a => Rel (graph bs s) a u)).card ≤ 82 :=
  upper_degree (fresh bs s) (jobs_normal hn (fun _ => 0)) u

theorem lower [Fintype ι] (bs : List (Block ι)) (s : ι) (i : Fin (graph bs s).length) :
    (Finset.univ.filter (Rel (graph bs s) i)).card ≤ 4 :=
  lower_degree (short bs s) i

theorem augmented_upper [Fintype ι] {bs : List (Block ι)} (hn : Normal bs)
    (s : ι) (b : Bool) (u : U bs) :
    (Finset.univ.filter (fun a => Orders.augmented (Rel (graph bs s)) (Z bs b) a u)).card ≤ 82 :=
  augmented_upper_degree (fresh bs s) (jobs_normal hn (fun _ => 0)) u b

theorem augmented_lower [Fintype ι] (bs : List (Block ι)) (s : ι)
    (b : Bool) (i : Option (Fin (graph bs s).length)) :
    (Finset.univ.filter (Orders.augmented (Rel (graph bs s)) (Z bs b) i)).card ≤ 4 :=
  augmented_lower_degree (short bs s) _ i

theorem size [Fintype ι] {bs : List (Block ι)} (hn : Normal bs) (s : ι) :
    Fintype.card (Fin (graph bs s).length ⊕ U bs) ≤ 25 + 770 * bs.length := by
  have h := order_size (js := jobs bs) (exhaustive hn s)
  rw [jobs_length] at h
  exact h

#print axioms Study003.Graph.Alloc.complete
#print axioms Study003.Graph.Alloc.exhaustive
#print axioms Study003.Graph.Alloc.covered
#print axioms Study003.Graph.Alloc.connected
#print axioms Study003.Graph.Alloc.height
#print axioms Study003.Graph.Alloc.upper
#print axioms Study003.Graph.Alloc.lower
#print axioms Study003.Graph.Alloc.augmented_upper
#print axioms Study003.Graph.Alloc.augmented_lower
#print axioms Study003.Graph.Alloc.size

end
end Study003.Graph.Alloc
