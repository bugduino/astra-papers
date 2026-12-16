import LayoutMatrix

/-! Compact a bit vector by a computed mask. The input cursor advances
even when the current bit is discarded. -/
namespace Study003.Stacks.Layout
open Fast
variable {A : Type} [Size A] [Wire A]

def compact (n : ℕ) (keep data : ℕ → Bool) : Bits :=
  ((List.range n).filter keep).map data

theorem compact_fast {n : A → ℕ} {k d : A × ℕ → Bool} (h : Fast n) (u : Fast k) (v : Fast d) :
    Fast (fun x => compact (n x) (fun i => k (x,i)) (fun i => d (x,i))) := by
  let step := fun t : (A × ℕ) × Bits =>
    ((t.1.1,t.1.2+1),if k t.1 then t.2 ++ [d t.1] else t.2)
  have st : Fast step := (first.trans (same.par inc)).pair
    ((first.trans u).cond (((first.trans v).pair second).trans append) second)
  have lp := st.simpleCount 2 (by
    rintro ⟨⟨a,i⟩,s⟩
    simp only [step]
    split <;> simp <;> omega)
  apply ((h.pair ((same.pair (const zero)).pair (const nil))).trans (lp.trans second)).cast
  intro x
  have H (j : ℕ) : step^[j] ((x,0),[]) =
      ((x,j),compact j (fun i => k (x,i)) (fun i => d (x,i))) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      cases he : k (x,j) <;> simp [step,compact,List.range_succ,he]
  exact congrArg Prod.snd (H _)

variable {V : Type} [DecidableEq V]

/-- Selecting last occurrences matches the order of List.dedup, including
the case where an earlier row and a later row share a token. -/
theorem compact_eq (xs : List V) (k d : ℕ → Bool) (p : V → Bool)
    (ht : ∀ i : Fin xs.length, k i.val = true ↔ xs.get i ∉ xs.drop (i.val+1))
    (hv : ∀ i : Fin xs.length, d i.val = p (xs.get i)) :
    compact xs.length k d = xs.dedup.map p := by
  induction xs generalizing k d with
  | nil => simp [compact]
  | cons a xs ih =>
    have tail := ih (k ∘ Nat.succ) (d ∘ Nat.succ)
      (fun i => by simpa using ht i.succ)
      (fun i => by simpa using hv i.succ)
    have h : k 0 = true ↔ a ∉ xs := by simpa using ht ⟨0,by simp⟩
    have e : d 0 = p a := by simpa using hv ⟨0,by simp⟩
    unfold compact at tail ⊢
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    by_cases ha : a ∈ xs
    · rw [if_neg (mt h.mp (not_not.mpr ha)), List.dedup_cons_of_mem ha]
      rw [List.map_map]; exact tail
    · rw [if_pos (h.mpr ha), List.dedup_cons_of_not_mem ha,List.map_cons,List.map_cons,e,List.map_map]
      exact congrArg (List.cons _) tail

omit [DecidableEq V] in
theorem later {v : V} (xs : List V) (m : ℕ) :
    v ∈ xs.drop m ↔ ∃ j : Fin xs.length, m ≤ j.val ∧ xs.get j = v := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    cases m with
    | zero => simp [List.mem_iff_get]
    | succ m =>
      rw [List.drop_succ_cons,ih]
      constructor
      · rintro ⟨j,h,e⟩
        exact ⟨j.succ,Nat.succ_le_succ h,e⟩
      · rintro ⟨⟨_|j,h⟩,le,e⟩
        · exact False.elim (Nat.not_succ_le_zero _ le)
        · exact ⟨⟨j,Nat.lt_of_succ_lt_succ h⟩,Nat.le_of_succ_le_succ le,e⟩

def lastAt (n : ℕ) (eq : ℕ → ℕ → Bool) (i : ℕ) :=
  !finds n (fun j => decide (i < j) && eq j i)

theorem lastAt_eq (xs : List V) (eq : ℕ → ℕ → Bool)
    (ok : ∀ i j : Fin xs.length, eq i.val j.val = decide (xs.get i = xs.get j))
    (i : Fin xs.length) :
    lastAt xs.length eq i.val = true ↔ xs.get i ∉ xs.drop (i.val+1) := by
  simp only [lastAt, Bool.not_eq_true', ← Bool.not_eq_true, finds_iff, Bool.and_eq_true,
    ok,decide_eq_true_eq,later]
  rfl

theorem last_fast {n : A → ℕ} {eq : A → ℕ → ℕ → Bool}
    (hn : Fast n) (he : Fast (fun z : (A × ℕ) × ℕ => eq z.1.1 z.1.2 z.2)) :
    Fast (fun z : A × ℕ => lastAt (n z.1) (eq z.1) z.2) := by
  have a : Fast (fun z : (A × ℕ) × ℕ => z.1.1) := first.trans first
  have i : Fast (fun z : (A × ℕ) × ℕ => z.1.2) := first.trans second
  have j : Fast (fun z : (A × ℕ) × ℕ => z.2) := second
  exact (search (first.trans hn) ((i.lt j).both (((a.pair j).pair i).trans he))).flip

end Study003.Stacks.Layout
