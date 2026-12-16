import Allocation
import Alignment

/-! Address-by-address reading of the variable, auxiliary and path bits. -/
namespace Study003.Graph.Alloc
noncomputable section
open Classical Finset Study003.Link

variable {ι : Type} {bs : List (Block ι)}

theorem flipped (f : U bs → ℝ) (α : I bs → Bool) (i : I bs) :
    pairAt (f ∘ flipPerm α) (named bs i) = readPair (pairAt f (named bs i)) (α i) := by
  cases h : α i <;> simp [named,flipPerm,flipAt,pairAt,readPair,Link.flip,h]

def choices (σ : ι → Bool) (a : Bits (aCount bs)) (x : Bits (pCount bs+2)) :
    I bs → Bool := Sum.elim σ (Sum.elim a x)

theorem read_aux (f : U bs → ℝ) (σ : ι → Bool)
    (a : Bits (aCount bs)) (x : Bits (pCount bs+2))
    (cs : List (Cmd (U bs) ι)) (r : ℕ) (u : Bits (auxCount cs))
    (ok : Sequential bs r cs) (sz : r+auxCount cs = aCount bs)
    (matchA : ∀ i j, r + i.val = j.val → u i = a j) :
    reads f (f ∘ flipPerm (choices (bs := bs) σ a x)) cs u := by
  induction cs generalizing r with
  | nil => trivial
  | cons c cs ih =>
    cases c with
    | entry v w i =>
      obtain ⟨⟨j,rfl,rfl⟩,ok⟩ := ok
      exact ⟨rfl,rfl,ih r u ok sz matchA⟩
    | aux v w A xs =>
      obtain ⟨⟨j,rfl,rfl⟩,rfl,ok⟩ := ok
      rw [auxCount] at sz
      have lt : r < aCount bs := by omega
      refine ⟨rfl,rfl,?_,ih (r+1) (remaining u) ok (by omega) ?_⟩
      · rw [aux,dif_pos lt,flipped]
        exact congrArg (readPair _) (matchA ⟨0,Nat.succ_pos _⟩ ⟨r,lt⟩ (Nat.add_zero _)).symm
      · intro i j h
        exact matchA i.succ j (by simp only [Fin.val_succ]; omega)

theorem read_path (f : U bs → ℝ) (σ : ι → Bool)
    (a : Bits (aCount bs)) (x : Bits (pCount bs+2))
    {r : ℕ} (size : pCount bs+2 = r+1) :
    let g := f ∘ flipPerm (choices (bs := bs) σ a x)
    pairAt g (S bs) = readPair (pairAt f (S bs)) (headBit (resize size x)) ∧
    Dest f g (P bs) (Z bs) 0 (commands bs) (remaining (resize size x)) := by
  dsimp only
  constructor
  · rw [S,path,dif_pos (by omega),flipped]
    exact congrArg (readPair _) (resize_bit size x 0 0 rfl).symm
  · intro i
    have same : (if i.val < middle (commands bs) then P bs (0+i.val) else Z bs) =
        path bs (i.val+1) := by
      have h : middle (commands bs) = pCount bs := commands_path bs
      split
      · simp [P]
      · rw [Z,show i.val = pCount bs by omega]
    dsimp only
    rw [same,path,dif_pos (by omega),flipped]
    exact congrArg (readPair _) (resize_bit size x i.succ ⟨i.val+1,by omega⟩ rfl).symm

theorem all_choices [Fintype ι] (bs : List (Block ι)) (f : U bs → ℝ)
    (test : Test) (s : ι) (hf : ∀ u, f u ≤ 1) :
    letI : DecidableEq (I bs) := Classical.typeDecidableEq _
    orbit flipPerm (signal test (graph bs s) (Z bs false) (Z bs true)) f =
      orientationSum test (pairAt f (S bs)) (pairs f (T bs)) s (pairs f (P bs))
        (pairAt f (Z bs)) ((jobs bs).map (Job.block f)) := by
  letI : DecidableEq (I bs) := Classical.typeDecidableEq _
  unfold orbit
  let E := Equiv.sumArrowEquivProdArrow ι (Fin (aCount bs) ⊕ Fin (pCount bs + 2)) Bool
  rw [← E.symm.sum_comp, Fintype.sum_prod_type, orientationSum, ← job_items]
  apply sum_congr rfl
  intro σ _
  let F := Equiv.sumArrowEquivProdArrow (Fin (aCount bs)) (Fin (pCount bs+2)) Bool
  rw [← F.symm.sum_comp,Fintype.sum_prod_type,← sum_aux]
  apply Fintype.sum_equiv (resize (commands_aux bs).symm)
  intro a
  let u := resize (commands_aux bs).symm a
  let ss := runSteps f (T bs) s (P bs) (Z bs) σ 0 (commands bs) u
  have n : pCount bs + 2 = ss.length + 1 := by
    unfold ss
    rw [step_count,show middle (commands bs) = pCount bs from commands_path bs]
  change _ = pathSum test _ ss * auxProduct f (T bs) σ (commands bs) u
  rw [← path_sum,sum_mul]
  apply Fintype.sum_equiv (resize n)
  intro x
  have rd := read_path f σ a x n
  apply real_path test f (f ∘ flipPerm (choices (bs := bs) σ a x)) (fun _ => hf _)
    (S bs) (T bs) s (P bs) (Z bs) σ (commands bs) u (resize n x)
    _ _ rd.1 rd.2
  · intro i
    exact flipped f _ (.inl i)
  · apply read_aux _ _ _ _ _ 0 _ (sequence bs) (by rw [zero_add,commands_aux])
    intro i j e
    exact resize_bit _ _ _ _ (by omega)

#print axioms all_choices

end
end Study003.Graph.Alloc
