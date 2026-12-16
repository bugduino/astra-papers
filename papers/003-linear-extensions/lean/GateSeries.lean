import GateRows

/-! Indexed access to concatenated lists. The read program computes
the selected fields of one item, even if the on-paper item type itself
is not a register type. -/
namespace Study003.Stacks.Layout.Gate
open Fast
variable {A B T U : Type} [Size A] [Wire A] [Size B] [Wire B] [Size U]
  {d : T} {v : T → U} {xs ys : A → List T} {n : A → ℕ}

structure Series (d : T) (v : T → U) (xs : A → List T) : Prop where
  len : Fast (fun x => (xs x).length)
  get : Fast (fun z : A × ℕ => v ((xs z.1)[z.2]?.getD d))

namespace Series

omit [Wire A] [Wire B] in
theorem pull {f : B → A} (h : Series d v xs) (hf : Fast f) :
    Series d v (fun x => xs (f x)) :=
  ⟨hf.trans h.len,(hf.par same).trans h.get⟩

omit [Wire A] in
theorem cast (h : Series d v xs) (e : ∀ a, xs a = ys a) : Series d v ys :=
  funext e ▸ h

theorem nil (hd : Fast (fun _ : Unit => v d)) : Series d v (fun _ : A => []) :=
  ⟨const zero,(const hd).cast (fun _ => by simp)⟩

theorem cons {f : A → T} (hf : Fast (fun a => v (f a))) (h : Series d v xs) :
    Series d v (fun a => f a :: xs a) := by
  refine ⟨h.len.trans inc,?_⟩
  apply ((second.trans empty).cond (first.trans hf) ((same.par dec).trans h.get)).cast
  rintro ⟨a,_|i⟩ <;> simp

theorem append (h : Series d v xs) (j : Series d v ys) :
    Series d v (fun x => xs x ++ ys x) := by
  refine ⟨(h.len.plus j.len).cast fun _ => List.length_append.symm,?_⟩
  have l : Fast (fun z : A × ℕ => (xs z.1).length) := first.trans h.len
  have i : Fast (fun z : A × ℕ => z.2) := second
  apply ((i.lt l).cond h.get ((first.pair (i.minus l)).trans j.get)).cast
  rintro ⟨x,i⟩
  by_cases H : i < (xs x).length
  · simp [H,List.getElem?_append_left H]
  · simp [H,List.getElem?_append_right (le_of_not_gt H)]

theorem cond {f : A → Bool} (k : Fast f) (h : Series d v xs) (j : Series d v ys) :
    Series d v (fun x => if f x then xs x else ys x) := by
  refine ⟨(k.cond h.len j.len).cast ?_,((first.trans k).cond h.get j.get).cast ?_⟩
  all_goals intro z; split <;> rfl

theorem table {f : A → ℕ → T} (hn : Fast n) (hd : Fast (fun _ : Unit => v d))
    (hf : Fast (fun z : A × ℕ => v (f z.1 z.2))) :
    Series d v (fun a => (List.range (n a)).map (f a)) := by
  refine ⟨hn.cast (fun _ => by simp),?_⟩
  apply ((second.lt (first.trans hn)).cond hf (const hd)).cast
  rintro ⟨a,i⟩
  by_cases H : i < n a
  · simp [H,List.getElem?_eq_getElem]
  · simp [H,List.getElem?_eq_none (show (List.range (n a)).length ≤ i by simpa using le_of_not_gt H)]

theorem collect {f : A → ℕ → List T} (hn : Fast n) (hd : Fast (fun _ : Unit => v d))
    (hf : Series d v (fun z : A × ℕ => f z.1 z.2)) :
    Series d v (fun a => (List.range (n a)).flatMap (f a)) := by
  let rs := fun a => (List.range (n a)).map (f a)
  have L : Fast (fun a => (rs a).length) := hn.cast (fun _ => by simp [rs])
  have K : Series d v (fun z : A × ℕ => (rs z.1)[z.2]?.getD []) := by
    apply (cond (second.lt (first.trans hn)) hf (nil hd)).cast
    rintro ⟨a,i⟩
    by_cases H : i < n a
    · simp [rs,H,List.getElem?_eq_getElem]
    · simp [rs,H,List.getElem?_eq_none
        (show (List.range (n a)).length ≤ i by simpa using le_of_not_gt H)]
  have C := tokenCount (rs:=rs) L K.len
  have P := tokenPlace (rs:=rs) L K.len
  simp only [List.flatMap_def]
  refine ⟨C,?_⟩
  have q := ((first.pair (P.trans first)).pair (P.trans second)).trans K.get
  apply ((second.lt (first.trans C)).cond q (const hd)).cast
  rintro ⟨a,i⟩
  change _ = v ((rs a).flatten[i]?.getD d)
  by_cases h : i < (rs a).flatten.length
  · simp only [decide_eq_true_eq,if_pos h,addr,flat_get _ _ h]
  · simp only [decide_eq_true_eq,if_neg h,List.getElem?_eq_none (le_of_not_gt h)];rfl

end Series

end Study003.Stacks.Layout.Gate
