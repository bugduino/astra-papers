import Shape
namespace Astra.Finite
noncomputable section
open Classical Finset Real
variable {J : Type} [Fintype J] {n l m : ℕ} {a b f g : Fn J}

def Fast (n : ℕ) (f : Fn J) :=
  ∃ u : Family J, Built n u ∧ Regular n u ∧ ∀ x, value (u x) x = f x

lemma Fast.bare {v : Line J} (r : Regular 0 (fun _ => v)) : Fast 0 (value v) :=
  ⟨_,Built.base r,r,fun _ => rfl⟩

lemma Fast.zero : Fast 0 (0 : Fn J) := by
  have z : Regular 0 (fun _ : V J => 0) := by
    refine ⟨fun _ _ => ⟨0,by simp⟩,fun p q s hs _ => ?_⟩
    simp [hs]
  exact ⟨_,Built.base z,z,fun x => value_zero x⟩

lemma Fast.plus (x : Fast n f) (y : Fast n g) : Fast (n+1) (f+g) := by
  obtain ⟨_,a,p,e⟩ := x
  obtain ⟨_,b,q,d⟩ := y
  exact ⟨_,a.plus b (p.plus q),p.plus q,fun i => by simp [e,d]⟩

lemma Fast.minus (x : Fast n f) (y : Fast n g) : Fast (n+1) (f-g) := by
  obtain ⟨_,a,p,e⟩ := x
  obtain ⟨_,b,q,d⟩ := y
  exact ⟨_,a.minus b (p.minus q),p.minus q,fun i => by simp [e,d]⟩

lemma Fast.maximum (x : Fast n f) (y : Fast n g) : Fast (n+1) (f ⊔ g) := by
  obtain ⟨_,a,p,e⟩ := x
  obtain ⟨_,b,q,d⟩ := y
  have r := (p.higher q).up (Nat.le_succ n)
  exact ⟨_,a.higher b r,r,fun i => by simp [e,d]⟩

lemma Fast.up (x : Fast n f) : Fast (n+1) f := by simpa using x.maximum x
lemma Fast.mono (x : Fast n f) (h : n ≤ m) : Fast m f := by
  induction h with
  | refl => exact x
  | step _ ih => exact ih.up

lemma Fast.neg (x : Fast n f) : Fast (n+1) (-f) := by
  simpa using (Fast.zero.mono (Nat.zero_le n)).minus x
lemma Fast.minimum (x : Fast n f) (y : Fast n g) : Fast (n+3) (f ⊓ g) := by
  simpa [neg_sup] using (x.neg.maximum y.neg).neg

inductive Op | plus | high | low

def join (o : Op) (f g : Fn J) : Fn J :=
  match o with
  | .plus => f+g
  | .high => f ⊔ g
  | .low => f ⊓ g

lemma join_symm (o : Op) (f g : Fn J) : join o f g = join o g f := by
  cases o <;> simp [join,sup_comm,inf_comm,add_comm]

inductive Formula (J : Type) [Fintype J] : ℕ → Fn J → Prop
  | leaf {f} : Fast 0 f → Fast 0 (-f) → Formula J 1 f
  | pair (o : Op) {l m f g} : Formula J l f → Formula J m g → Formula J (l+m) (join o f g)

lemma Formula.pos (h : Formula J l f) : 0 < l := by
  induction h with
  | leaf => decide
  | pair => omega

lemma Formula.neg (h : Formula J l f) : Formula J l (-f) := by
  induction h with
  | leaf x y => exact .leaf y (by simpa using x)
  | pair o _ _ u v =>
    cases o with
    | plus => simpa [join,neg_add,add_comm] using Formula.pair .plus u v
    | high => simpa [join,neg_sup] using Formula.pair .low u v
    | low => simpa [join,neg_inf] using Formula.pair .high u v

lemma constant_both {v : Line J} (r : Regular 0 (fun _ => v)) :
    Formula J 1 (value v) := by
  apply Formula.leaf (Fast.bare r)
  have he (p) : value (-v) p = - value v p := by simpa using value_sub 0 v p
  have z : Regular 0 (fun _ : V J => -v) := by
    constructor
    · intro p i
      obtain ⟨a,ha⟩ := r.1 p i
      exact ⟨-a,by simp [ha]⟩
    · intro p q s hs h
      simpa only [he,neg_sub_neg,abs_sub_comm] using r.2 p q s hs h
  convert Fast.bare z using 1
  funext p
  exact (he _).symm

/-- An unrolling of the output. Depth is an upper bound and the second
index is the exact number of leaves of the unrolling. -/
inductive Rational (J : Type) : ℕ → ℕ → Fn J → Prop
  | var (i : J) : Rational J 0 1 (fun x => x i)
  | const {c : ℝ} : 0 < c → Rational J 0 1 (fun _ => c)
  | up {n l f} : Rational J n l f → Rational J (n+1) l f
  | mul {n l m f g} : Rational J n l f → Rational J n m g → Rational J (n+1) (l+m) (f*g)
  | div {n l m f g} : Rational J n l f → Rational J n m g → Rational J (n+1) (l+m) (f/g)
  | add {n l m f g} : Rational J n l f → Rational J n m g → Rational J (n+1) (l+m) (f+g)

end
end Astra.Finite
