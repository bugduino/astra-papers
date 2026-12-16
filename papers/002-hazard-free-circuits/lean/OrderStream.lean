import ChoiceStream

/-! Sort an explicit enumeration and discard repeated entries.
The comparison count includes each rejected occurrence. -/
namespace Hazard.Build.Costed.ScheduleRows
open Fast Public Packing Tables BinaryField.Scan
variable {T U : Type}

section
variable [LinearOrder T]

def place (x : T) : List T → Job (List T)
  | [] => ⟨[x],1⟩
  | y :: ys =>
    if x < y then ⟨x :: y :: ys,2⟩
    else if x = y then ⟨y :: ys,3⟩
    else
      let z := place x ys
      ⟨y :: z.out,z.cost+4⟩

theorem place_mem (x a : T) (ys : List T) :
    a ∈ (place x ys).out ↔ a = x ∨ a ∈ ys := by
  induction ys with
  | nil => simp [place]
  | cons y ys ih =>
    rw [place]
    split_ifs with h e
    · simp
    · simp [e]
    · simp only [List.mem_cons,ih]
      tauto

theorem place_sorted (x : T) (ys : List T) (h : ys.Sorted (· < ·)) :
    (place x ys).out.Sorted (· < ·) := by
  induction ys with
  | nil => simp [place]
  | cons y ys ih =>
    have H := List.pairwise_cons.mp h
    rw [place]
    split_ifs with l e
    · apply List.pairwise_cons.mpr
      refine ⟨?_,h⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|u
      · exact l
      · exact l.trans (H.1 a u)
    · exact h
    · refine List.pairwise_cons.mpr ⟨?_,ih H.2⟩
      intro a ha
      rcases (place_mem _ _ _).mp ha with rfl|u
      · exact lt_of_le_of_ne (le_of_not_gt l) (Ne.symm e)
      · exact H.1 _ u

theorem place_time (x : T) (ys : List T) :
    (place x ys).out.length ≤ ys.length+1 ∧ (place x ys).cost ≤ 4*ys.length+1 := by
  induction ys with
  | nil => simp [place]
  | cons y ys ih =>
    rw [place]
    split_ifs <;> simp only [List.length_cons] <;> constructor <;> omega

def reorder : List T → Job (List T)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let t := reorder xs
    let a := place x t.out
    ⟨a.out,t.cost+a.cost+1⟩

def reorderTime (u : ℕ) := 1+u*(4*u+2)

theorem reorder_ok (xs : List T) :
    (∀ a, a ∈ (reorder xs).out ↔ a ∈ xs) ∧ (reorder xs).out.Sorted (· < ·) ∧
    (reorder xs).out.length ≤ xs.length ∧ (reorder xs).cost ≤ reorderTime xs.length := by
  induction xs with
  | nil => simp [reorder,reorderTime]
  | cons x xs ih =>
    obtain ⟨mem,h,sz,t⟩ := ih
    obtain ⟨l,c⟩ := place_time x (reorder xs).out
    rw [reorder]
    refine ⟨fun a => by simp [place_mem,mem],place_sorted x _ h,
      l.trans (Nat.succ_le_succ sz),?_⟩
    have H := Nat.mul_le_mul_left xs.length
      (show 4*xs.length+2 ≤ 4*(xs.length+1)+2 by omega)
    simp only [List.length_cons,reorderTime,Nat.succ_mul] at *
    omega
end

def ordered [LinearOrder U] (key : T → U) (inj : Function.Injective key) (xs : List T) :=
  letI := LinearOrder.lift' key inj
  reorder xs

theorem ordered_ok [Fintype T] [LinearOrder U] (key : T → U) (inj : Function.Injective key)
    (xs : List T) (full : ∀ t, t ∈ xs) :
    (ordered key inj xs).out = (orderedList key inj).val ∧
    (ordered key inj xs).cost ≤ reorderTime xs.length := by
  letI := LinearOrder.lift' key inj
  obtain ⟨eq,h,_,l⟩ := reorder_ok xs
  have E : (reorder xs).out.toFinset = Finset.univ := by
    ext a
    simp [eq,full]
  have F := (List.toFinset_sort _ h.nodup).mpr h.le_of_lt
  rw [E] at F
  exact ⟨F.symm,l⟩

variable {n k b : ℕ}

def choicesJob (L : Source n) (v : Profile k b) :=
  let a := supply L v
  let s := ordered (choiceKey (support L) v) (key_inj _ _) a.out
  Job.mk s.out (a.cost+s.cost)

def choicesTime (k b : ℕ) := supplyTime k b + reorderTime (2^(48*k))

theorem choices_ok (L : Source n) (v : Profile k b)
    (bounds : ∀ j, 0 < (L j).length ∧ (L j).length ≤ 2^(48*j)) :
    (choicesJob L v).out = (listChoices (support L) v).val ∧
    (choicesJob L v).cost ≤ choicesTime k b := by
  obtain ⟨l,c⟩ := supply_ok L v bounds
  obtain ⟨e,h⟩ := ordered_ok (choiceKey (support L) v) (key_inj _ _) _ (supply_all L v)
  have m : reorderTime (supply L v).out.length ≤ reorderTime (2^(48*k)) := by
    unfold reorderTime
    gcongr
  exact ⟨e,Nat.add_le_add c (h.trans m)⟩

theorem choices_small : Small (fun x => choicesTime x.k (Packing.width x.n)) := by
  have g : Small (fun x => x.k/Packing.width x.n + 1) :=
    dominated (smallK.add (number 1)) (fun _ => Nat.succ_le_succ (Nat.div_le_self _ _))
  have s : Small (fun x => 2^(48*x.k)) := by
    apply dominated (twoK.power 48)
    intro x
    rw [← pow_mul,mul_comm 48]
  have one := number 1
  have pair := (loop_small (s.times s) one).add (loop_small s (loop_small s (number 3)))
  have supply := (loop_small s one).add (one.add (g.times (pair.add one)))
  exact supply.add (one.add (s.times (((number 4).times s).add (number 2))))

end Hazard.Build.Costed.ScheduleRows
