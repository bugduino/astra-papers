import LayoutTokens

/-! Address a stream of variable-length rows by row and position.
The cursor stops at the first row whose end exceeds the requested
position. Empty rows do not consume positions. -/
namespace Study003.Stacks.Layout
open Fast Graph
variable {V : Type}

def startAt (rs : Rows V) (i : ℕ) := (rs.take i).flatten.length

theorem next_start (rs : Rows V) (i : ℕ) :
    startAt rs (i+1) = startAt rs i + (rs[i]?.getD []).length := by
  by_cases h : i < rs.length
  · unfold startAt
    rw [List.take_succ_eq_append_getElem h,List.getElem?_eq_getElem h]
    rw [List.flatten_append,List.length_append]
    simp
  · have L := le_of_not_gt h
    simp [startAt,List.take_of_length_le L,List.take_of_length_le (L.trans (Nat.le_succ i)),
      List.getElem?_eq_none L]

theorem start_mono (rs : Rows V) : Monotone (startAt rs) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [next_start]
  exact Nat.le_add_right _ _

def advance (rs : Rows V) (pos i : ℕ) :=
  if startAt rs (i+1) ≤ pos then i+1 else i

def rowFor (rs : Rows V) (pos : ℕ) :=
  (advance rs pos)^[rs.length] 0

def colFor (rs : Rows V) (pos : ℕ) :=
  pos - startAt rs (rowFor rs pos)

theorem locate (rs : Rows V) (i : Fin rs.length) (j : Fin (rs.get i).length) :
    let pos := startAt rs i.val+j.val
    rowFor rs pos = i.val ∧ colFor rs pos = j.val := by
  let pos := startAt rs i.val+j.val
  have E : pos < startAt rs (i.val+1) := by
    rw [next_start,List.getElem?_eq_getElem i.isLt]
    exact Nat.add_lt_add_left j.isLt _
  have aux (t : ℕ) : (advance rs pos)^[t] 0 = min t i.val := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih,advance]
      by_cases h : t < i.val
      · rw [min_eq_left h.le,min_eq_left h,if_pos]
        exact (start_mono rs h).trans (Nat.le_add_right _ _)
      · have g := le_of_not_gt h
        rw [min_eq_right g,min_eq_right (g.trans (Nat.le_succ t)),if_neg (not_le.mpr E)]
  have he : rowFor rs pos = i.val := (aux _).trans (min_eq_right i.isLt.le)
  exact ⟨he,by change colFor rs pos = _;rw [colFor,he];exact Nat.add_sub_cancel_left _ _⟩

theorem token_at (rs : Rows V) (i : Fin rs.length) (j : Fin (rs.get i).length) :
    rs.flatten[startAt rs i.val+j.val]? = some ((rs.get i).get j) := by
  induction rs with
  | nil => exact Fin.elim0 i
  | cons a rs ih =>
    rw [List.flatten_cons]
    rcases i with ⟨_|i,hi⟩
    · change (a ++ rs.flatten)[0+j.val]? = some (a.get j)
      rw [zero_add,List.getElem?_append_left (show j.val < a.length from j.isLt),
        List.getElem?_eq_getElem (show j.val < a.length from j.isLt)]
      rfl
    · have h : startAt (a::rs) (i+1) = a.length+startAt rs i := by simp [startAt]
      simp only [h,add_assoc]
      rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩ j

theorem coordinates (rs : Rows V) (k : Fin rs.flatten.length) :
    ∃ (i : Fin rs.length) (j : Fin (rs.get i).length),
      rowFor rs k.val = i.val ∧ colFor rs k.val = j.val ∧
        rs.flatten.get k = (rs.get i).get j := by
  have H (s : Rows V) (p : ℕ) (hp : p < s.flatten.length) :
      ∃ (i : Fin s.length) (j : Fin (s.get i).length), p = startAt s i.val+j.val := by
    induction s generalizing p with
    | nil => simp at hp
    | cons a s ih =>
      by_cases h : p < a.length
      · exact ⟨⟨0,by simp⟩,⟨p,h⟩,(zero_add p).symm⟩
      simp only [List.flatten_cons,List.length_append] at hp
      obtain ⟨i,j,e⟩ := ih (p-a.length) (by omega)
      refine ⟨i.succ,j,?_⟩
      have g : startAt (a::s) i.succ.val = a.length+startAt s i.val := by simp [startAt]
      rw [g]
      omega
  obtain ⟨i,j,e⟩ := H rs k.val k.isLt
  have E := token_at rs i j
  rw [← e,List.getElem?_eq_getElem k.isLt] at E
  obtain ⟨u,v⟩ := locate rs i j
  exact ⟨i,j,e.symm ▸ u,e.symm ▸ v,Option.some.inj E⟩

theorem row_mem (rs : Rows V) (i : Fin rs.length) (x : V) :
    x ∈ rs.get i ↔ ∃ k : Fin rs.flatten.length,
      rowFor rs k.val = i.val ∧ rs.flatten.get k = x := by
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    obtain ⟨bound,e⟩ := List.getElem?_eq_some_iff.mp (token_at rs i j)
    exact ⟨⟨_,bound⟩,(locate rs i j).1,e⟩
  · rintro ⟨k,h,rfl⟩
    obtain ⟨r,j,e,_,eq⟩ := coordinates rs k
    have H : r = i := Fin.ext (e.symm.trans h)
    subst r
    rw [eq]
    exact List.get_mem _ _

variable {A : Type} [Size A] [Wire A] {W : A → Type} {rs : ∀ a, Rows (W a)}

def spanAt (rs : Rows V) (i : ℕ) := (rs[i]?.getD []).length

theorem starts (hs : ∀ a, Graph.Short (rs a))
    (h : Fast (fun z : A × ℕ => spanAt (rs z.1) z.2)) :
    Fast (fun z : A × ℕ => startAt (rs z.1) z.2) := by
  let step := fun z : (A × ℕ) × ℕ => ((z.1.1,z.1.2+1),z.2+spanAt (rs z.1.1) z.1.2)
  have st : Fast step := (first.trans (same.par inc)).pair (second.plus (first.trans h))
  have lp := st.simpleCount 5 (by
    rintro ⟨⟨a,i⟩,s⟩
    have bound : spanAt (rs a) i ≤ 4 := by
      unfold spanAt
      cases he : (rs a)[i]? with
      | none => simp
      | some x => exact (hs a x (List.mem_of_getElem? he)).2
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

theorem row_fast (n : Fast (fun x => (rs x).length))
    (h : Fast (fun z : A × ℕ => startAt (rs z.1) z.2)) :
    Fast (fun z : A × ℕ => rowFor (rs z.1) z.2) := by
  let step := fun z : (A × ℕ) × ℕ => (z.1,advance (rs z.1.1) z.1.2 z.2)
  have old : Fast (fun z : (A × ℕ) × ℕ => z.1) := first
  have i : Fast (fun z : (A × ℕ) × ℕ => z.2) := second
  have hi := ((old.trans first).pair (i.trans inc)).trans h
  have st : Fast step := (old.pair ((hi.le (old.trans second)).cond (i.trans inc) i)).cast
    (fun z => by simp [step,advance])
  have lp := st.simpleCount 1 (by
    rintro ⟨⟨a,p⟩,j⟩
    simp only [step,advance]
    split <;> simp only [szP,szN] <;> omega)
  apply (((first.trans n).pair (supply zero)).trans (lp.trans second)).cast
  rintro ⟨a,p⟩
  have E (j : ℕ) : step^[j] ((a,p),0) = ((a,p),(advance (rs a) p)^[j] 0) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
  exact congrArg Prod.snd (E _)

end Study003.Stacks.Layout
