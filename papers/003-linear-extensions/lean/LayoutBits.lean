import OutputTrack

/-! Address a row-major bit matrix and both endpoint vectors using only
addition, multiplication and bounded searches. -/
namespace Study003.Stacks.Layout
open Fast

def finds (n : ℕ) (f : ℕ → Bool) :=
  (List.ofFn fun i : Fin n => f i.val).any id

theorem finds_iff (n : ℕ) (f : ℕ → Bool) :
    finds n f = true ↔ ∃ i : Fin n, f i.val = true := by
  simp [finds,List.any_eq_true,List.mem_ofFn]

def lookup (n : ℕ) (edge : ℕ → ℕ → Bool) (i : ℕ) :=
  finds n fun r => finds n fun c => decide (c+n*r = i) && edge r c

theorem lookup_eq {n : ℕ} (e : ℕ → ℕ → Bool) (r c : Fin n) :
    lookup n e (c.val+n*r.val) = e r.val c.val := by
  apply Bool.eq_iff_iff.mpr
  simp only [lookup,finds_iff,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,h,ok⟩
    have H : (i,j) = (r,c) := finProdFinEquiv.injective (Fin.ext h)
    cases H
    exact ok
  · exact fun h => ⟨r,c,rfl,h⟩

def body (n : ℕ) (e : ℕ → ℕ → Bool) (x y : ℕ → Bool) (i : ℕ) :=
  if i < n*n then lookup n e i
  else if i < n*n+n then x (i-n*n) else y (i-(n*n+n))

def contents (n : ℕ) (e : ℕ → ℕ → Bool) (x y : ℕ → Bool) : Representation.Cell n → Bool
  | .inl (i,j) => e i.val j.val
  | .inr (.inl i) => x i.val
  | .inr (.inr i) => y i.val

theorem body_eq (n : ℕ) (e : ℕ → ℕ → Bool) (x y : ℕ → Bool)
    (a : Representation.Cell n) :
    body n e x y (Representation.index n a).val = contents n e x y a := by
  rcases a with ⟨r,c⟩|i|i
  · have H : c.val+n*r.val < n*n := (finProdFinEquiv (r,c)).isLt
    change body n e x y (c.val+n*r.val) = _
    rw [body,if_pos H,lookup_eq]; rfl
  · change body n e x y (n*n+i.val) = x i.val
    rw [body,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  · change body n e x y (n*n+(n+i.val)) = y i.val
    rw [body,if_neg (by omega),if_neg (by omega),show n*n+(n+i.val)-(n*n+n) = i.val by omega]

theorem pack_eq (n : ℕ) (e : ℕ → ℕ → Bool) (x y : ℕ → Bool) :
    List.replicate n true ++ false ::
      List.ofFn (fun i : Fin (n*n+(n+n)) => body n e x y i.val) =
    Representation.pack n (contents n e x y) := by
  unfold Representation.pack
  congr 3
  funext i
  obtain ⟨a,rfl⟩ := (Representation.index n).surjective i
  rw [Function.comp_apply,Equiv.symm_apply_apply,body_eq]

end Study003.Stacks.Layout
