import LayoutChunks

/-! Compile a concatenation of bounded-size batches. The number of
batches, the batch sizes and all reads may depend on the input. -/
namespace Study003.Stacks.Layout
open Fast Graph
variable {A : Type} [Size A] [Wire A] {W : A → Type} {rs : ∀ a, Rows (W a)}

theorem batch_starts (c : ℕ) (hs : ∀ a, ∀ v ∈ rs a, v.length ≤ c)
    (h : Fast (fun z : A × ℕ => spanAt (rs z.1) z.2)) :
    Fast (fun z : A × ℕ => startAt (rs z.1) z.2) := by
  let step := fun z : (A × ℕ) × ℕ => ((z.1.1,z.1.2+1),z.2+spanAt (rs z.1.1) z.1.2)
  have st : Fast step := (first.trans (same.par inc)).pair (second.plus (first.trans h))
  have lp := st.simpleCount (1+c) (by
    rintro ⟨⟨a,i⟩,s⟩
    have bound : spanAt (rs a) i ≤ c := by
      unfold spanAt
      cases he : (rs a)[i]? with
      | none => simp
      | some x => exact hs a x (List.mem_of_getElem? he)
    simp only [step,szP,szN]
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

theorem flat_get {T : Type} (ls : List (List T)) (i : ℕ) (h : i < ls.flatten.length) :
    ls.flatten[i]? = ((ls[rowFor ls i]?).getD [])[colFor ls i]? := by
  obtain ⟨r,j,p,q,e⟩ := coordinates ls ⟨i,h⟩
  change rowFor ls i = _ at p
  change colFor ls i = _ at q
  rw [p,q,List.getElem?_eq_getElem r.isLt,Option.getD_some,List.getElem?_eq_getElem h]
  change some _ = (ls.get r)[j.val]?
  rw [List.getElem?_eq_getElem j.isLt]
  exact congrArg some e

namespace Sheet
variable {d : A → Address} {v : A → List (Rows Address)}

theorem flatten (c : ℕ) (limit : ∀ a, ∀ s ∈ v a, s.length ≤ c)
    (len : Fast (fun x => (v x).length)) (hd : Fast d)
    (h : Sheet (fun z : A × ℕ => (v z.1)[z.2]?.getD []) (fun z => d z.1)) :
    Sheet (fun x => (v x).flatten) d := by
  have P := batch_starts c limit h.rows
  have R := row_fast len P
  have J : Fast (fun z : A × ℕ => colFor (v z.1) z.2) :=
    second.minus ((first.pair R).trans P)
  have L : Fast (fun a => (v a).flatten.length) := by
    apply ((same.pair len).trans P).cast
    intro a
    simp [startAt]
  have ok : Fast (fun z : A × ℕ => decide (z.2 < (v z.1).flatten.length)) :=
    second.lt (first.trans L)
  refine ⟨L,?_,?_⟩
  · have H := ((first.pair R).pair J).trans h.width
    apply (ok.cond H (const zero)).cast
    rintro ⟨x,i⟩
    by_cases he : i < (v x).flatten.length
    · simp only [decide_eq_true_eq,if_pos he,spanAt,flat_get _ _ he]
    · simp only [decide_eq_true_eq,if_neg he,spanAt,List.getElem?_eq_none (le_of_not_gt he)];rfl
  · have x : Fast (fun z : A × Place => z.1) := first
    have xi : Fast (fun z : A × Place => (z.1,z.2.1)) := first.pair (second.trans first)
    have H := ((x.pair (xi.trans R)).pair ((xi.trans J).pair (second.trans second))).trans h.cell
    apply ((xi.trans ok).cond H (x.trans hd)).cast
    rintro ⟨a,i,j⟩
    by_cases he : i < (v a).flatten.length
    · simp only [decide_eq_true_eq,if_pos he,value,flat_get _ _ he]
    · simp only [decide_eq_true_eq,if_neg he,value,List.getElem?_eq_none (le_of_not_gt he)];simp

end Sheet

end Study003.Stacks.Layout
