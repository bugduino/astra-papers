import FlagDepth
import Routing10
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I Q : Type} [Fintype I] [Fintype Q] {t k b a w h g ell z e u l R : ℕ}

abbrev Fields (l k t b a : ℕ) := Fin l → FieldData k t b a
abbrev Routes (I : Type) (l t : ℕ) := Fin l → Fin t → I
abbrev Row (l b a : ℕ) := Fin b × Fin l × Fin a

def viewRow (p : Routes I l t) (v : Fields l k t b a) (j : Row l b a) :=
  extend (p j.2.1) (localRow (chirpArray k t b (readLine (v j.2.1).1)
    (readLine (v j.2.1).2.1)) (gridVector (v j.2.1).2.2) (j.1,j.2.2))

def viewSum (p : Routes I l t) (v : Fields l k t b a) (x : I → Bool) (j : Row l b a) :=
  matrixTotal (v j.2.1) (x ∘ p j.2.1) (j.1,j.2.2)

lemma view_value (p : Routes I l t) (v : Fields l k t b a) (x : I → Bool) (j : Row l b a) :
    form (word x) (viewRow p v j) = viewSum p v x j := by
  rw [viewRow,form_ext]
  simp [viewSum,matrixTotal,form,word,localRow,gridVector,chirpArray,raw]

lemma view_at (p : Routes I l t) (v : Fields l k t b a) (j : Row l b a) (i : I) :
    viewRow p v j i = (viewSum p v (fun a => decide (a=i)) j : ℝ) := by
  rw [← view_value]
  simp [form,word,ite_mul]

def viewData (p : Routes I l t) (v : Fields l k t b a)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w) :
    Data I (Row l b a × Fin w) (Row l b a) (2^w) where
  rows := viewRow p v
  integer j i := ⟨_,(view_at p v j i).trans (Int.cast_natCast _).symm⟩
  bound j i := by
    rw [view_at,Nat.abs_cast]
    exact Nat.cast_le.mpr ((matrix_bound _ _ _).trans wide.le)
  report x j := pack w (viewSum p v x j.1) j.2
  agrees x y e j := by
    have cap (u) : viewSum p v u j < 2^w := (matrix_bound _ _ _).trans_lt wide
    rw [view_value,view_value,pack_inj (cap x) (cap y) (funext fun i => congrFun e (j,i))]

def joined (G : Groups I Q) (c : ∀ i, (G i).card ≤ 16384)
    (p : Routes I l t) (v : Fields l k t b a)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w) :=
  combineData (groupData G c) (viewData p v wide)

theorem joined_good (G : Groups I Q) (c : ∀ i, (G i).card ≤ 16384)
    (peel : Peel G 8 5 h)
    (p : Routes I l t) (v : Fields l k t b a)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w)
    (dense : Dense p e) (sp : Cover p R h) (hk : k ≤ R)
    (lim : ∀ i, Limit (checks (v i)) (2*g) u k)
    (gap : 2*(l * (k*(u+1)) + R*(e*(5*(Fintype.card I*(2*ell))))) < l * R * (u+1)) :
    let s := joined G c p v wide
    Apart (nullspace s.rows) h ∧ Robust (nullspace s.rows) g ell R h := by
  let s := joined G c p v wide
  have ker : ∀ x ∈ nullspace s.rows, solves G x := by
    intro x hx j
    rw [← group_form]
    exact hx (Sum.inl j)
  have hd : Distance (Set.range (groupRow G)) h := by
    let W := nullspace (groupRow G)
    have hv : ∀ x ∈ W, solves G x := by
      intro x hx j
      rw [← group_form]
      exact hx j
    intro x hx
    exact peel.apart (by decide) hv x (fun j => hx _ ⟨j,rfl⟩)
  have obstruction := combine_limits p (fun i => checks (v i)) hd dense sp hk lim
    (u:=5*(Fintype.card I*(2*ell))) (by simpa using gap)
  refine ⟨peel.apart (by decide) ker,robust_of_limit peel (by decide)
    (c:=5) (by decide) ker obstruction ?_⟩
  rintro x hx _ (⟨j,rfl⟩|⟨i,y,⟨⟨j,o⟩,rfl⟩,rfl⟩)
  · exact hx (Sum.inl j)
  · exact hx (Sum.inr (j,i,o))

#print axioms joined_good
end
end Astra.Finite
