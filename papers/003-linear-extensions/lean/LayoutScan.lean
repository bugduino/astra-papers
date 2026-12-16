import LayoutNamed

/-! Prefix scans over rows with nonconstant widths. During a scan
the cursor grows by one and the running total by at most the polynomial
size bound of the width program at the current cursor. -/
namespace Study003.Stacks.Layout
open Fast Graph Tape
variable {A : Type} [Size A] [Wire A] {W : A → Type} {rs : ∀ a, Rows (W a)}

theorem scan_starts (h : Fast (fun z : A × ℕ => spanAt (rs z.1) z.2)) :
    Fast (fun z : A × ℕ => startAt (rs z.1) z.2) := by
  let step := fun z : (A × ℕ) × ℕ => ((z.1.1,z.1.2+1),z.2+spanAt (rs z.1.1) z.1.2)
  have st : Fast step := (first.trans (same.par inc)).pair (second.plus (first.trans h))
  obtain ⟨_,p,hp,_,u⟩ := h
  have lp := st.count (Poly.id.add (Poly.id.mul hp)) (by
    rintro n ⟨⟨a,i⟩,s⟩
    let r := n+size ((a,i),s)
    have H (j : ℕ) (le : j ≤ n) : ∃ t, step^[j] ((a,i),s) = ((a,i+j),t) ∧ t ≤ s+j*p r := by
      induction j with
      | zero => exact ⟨s,rfl,by simp⟩
      | succ j ih =>
        obtain ⟨t,e,l⟩ := ih (by omega)
        rw [Function.iterate_succ_apply',e]
        refine ⟨_,rfl,?_⟩
        have b : size (a,i+j) ≤ r := by simp only [r,szP,szN];omega
        have m : spanAt (rs a) (i+j) ≤ p r := (u (a,i+j)).2.2.trans (mono hp b)
        rw [Nat.succ_mul,← add_assoc]
        exact Nat.add_le_add l m
    obtain ⟨t,e,l⟩ := H n le_rfl
    rw [e]
    have v := Nat.mul_le_mul_right (p r) (show n ≤ r from Nat.le_add_right _ _)
    change size ((a,i+n),t) ≤ r + r*p r
    simp only [szP,szN]
    have : r = n+(size a+i+s) := rfl
    omega)
  apply ((second.pair (first.trans ((supply zero).trans (supply zero)))).trans (lp.trans second)).cast
  rintro ⟨a,i⟩
  have E (j : ℕ) : step^[j] ((a,0),0) = ((a,j),startAt (rs a) j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,next_start]
      rfl
  exact congrArg Prod.snd (E i)

theorem tokenCount (l : Fast (fun a => (rs a).length))
    (h : Fast (fun z : A × ℕ => spanAt (rs z.1) z.2)) :
    Fast (fun a => (rs a).flatten.length) :=
  ((same.pair l).trans (scan_starts h)).cast fun _ => by simp [startAt]

theorem tokenPlace (l : Fast (fun a => (rs a).length))
    (h : Fast (fun z : A × ℕ => spanAt (rs z.1) z.2)) :
    Fast (fun z : A × ℕ => addr (rs z.1) z.2) := by
  have H := scan_starts h
  have R := row_fast l H
  exact R.pair (second.minus ((first.pair R).trans H))

variable {V : Type} [DecidableEq V]

theorem count_matches (xs : List V) (x : V) (n : ℕ) (f : ℕ → Bool)
    (ok : ∀ i : Fin xs.length, f i.val = decide (xs.get i = x)) :
    ((List.range (min n xs.length)).filter f).length = (xs.take n).count x := by
  induction xs generalizing n f with
  | nil => simp
  | cons y ys ih =>
    cases n with
    | zero => simp
    | succ n =>
      have e : f 0 = decide (y=x) := ok ⟨0,by simp⟩
      have H := ih n (f ∘ Nat.succ) (fun i => ok i.succ)
      rw [List.length_cons,show min (n+1) (ys.length+1) = min n ys.length+1 by omega,
        List.range_succ_eq_map,List.filter_cons,List.filter_map,e]
      by_cases h : y = x <;> simp [h,List.count_cons,H]

theorem minimum {f g : A → ℕ} (u : Fast f) (v : Fast g) :
    Fast (fun x => min (f x) (g x)) :=
  ((u.le v).cond u v).cast fun _ => by simp [min_def]

variable [∀ a, DecidableEq (W a)]
theorem count_fast {ls : ∀ a, List (W a)} {w : ∀ a, W a} {n : A → ℕ} {f : A × ℕ → Bool}
    (l : Fast (fun a => (ls a).length)) (u : Fast n) (h : Fast f)
    (ok : ∀ a, ∀ i : Fin (ls a).length, f (a,i.val) = decide ((ls a).get i = w a)) :
    Fast (fun a => ((ls a).take (n a)).count (w a)) := by
  apply ((compact_fast (minimum u l) h (const (flag true))).trans len).cast
  intro a
  rw [compact,List.length_map]
  exact count_matches _ _ _ _ (ok a)

end Study003.Stacks.Layout
