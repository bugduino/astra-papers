import Outputs
namespace Astra.Cert
noncomputable section
open Classical Finset
variable {s : Layout} {d D w : ℕ}

def matrixReport (tags : s.Tags) (p : Fin s.l → Fin s.t → s.Pos) (z : MatrixBank s d)
    (x : s.Pos → Bool) : s.Values :=
  ((fun i => s.axis tags (fun j => x (i,j)),fun j => s.axis tags (fun i => x (i,j))),
    fun i a => truncate s.v (matrixTotal (z.data i) (x ∘ p i) a))

def totalCost (s : Layout) (d D w : ℕ) :=
  Fintype.card (AxisPos s) * (w + (w + 256*work w)) + batchCost s.l s.k s.t s.b d D w

lemma bin_scalar (tags : s.Tags)
    (cap : ∀ a l, (univ.filter fun i => tags i a = l).card ≤ 256)
    (p : Fin s.l → Fin s.t → s.Pos) (z : MatrixBank s d)
    (D : ℕ) (i : AxisPos s) (x : s.Pos → Bool) :
    numbers s D (matrixReport tags p z x) (.inl i) =
      (binTotal tags (x ∘ axisAt (s:=s) i.1) i.2 : ℤ) := by
  have hh (f : Fin s.r → Bool) (a : Fin 4 × Fin s.q) : binTotal tags f a < 2^9 := by
    refine lt_of_le_of_lt (b:=(univ.filter fun i => tags i a.1 = a.2).card) ?_
      ((cap a.1 a.2).trans_lt (by decide))
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  rcases i with ⟨i|i,a⟩ <;>
    simp only [numbers,matrixReport,Layout.axis,axisAt,Sum.elim_inl,Sum.elim_inr,truncate,
      Nat.mod_eq_of_lt (hh _ _)] <;> rfl

lemma matrix_scalar (tags : s.Tags)
    (wide : s.t*(2*s.k)*(2*s.t^100)^4 < 2^s.v)
    (p : Fin s.l → Fin s.t → s.Pos) (z : MatrixBank s d)
    (D : ℕ) (i : DensePos s) (x : s.Pos → Bool) :
    numbers s D (matrixReport tags p z x) (.inr i) =
      finalV D z (fun l j => input (p l j)) i.1 i.2 x := by
  have hh := (matrix_bound (z.data i.2.1) (x ∘ p i.2.1) (i.1,i.2.2)).trans_lt wide
  rw [final_value]
  simp only [numbers,matrixReport,Sum.elim_inr,truncate,Nat.mod_eq_of_lt hh]
  rfl

theorem report_cost (tags : s.Tags)
    (cap : ∀ a l, (univ.filter fun i => tags i a = l).card ≤ 256)
    (wide : s.t*(2*s.k)*(2*s.t^100)^4 < 2^s.v)
    (p : Fin s.l → Fin s.t → s.Pos) (z : MatrixBank s d)
    (ht : s.t ≤ 256^D) (hb : s.b*(2*s.k) ≤ 256^D) (w : ℕ) :
    Proves (Inputs s.Pos) (Signal (fun x => unpack s D w (matrixReport tags p z x)))
      (totalCost s d D w) := by
  have h1 := parallel _ (fun i : AxisPos s =>
    hash_cost w tags (fun j => input (axisAt (s:=s) i.1 j)) i.2 cap
      (P:=Inputs s.Pos) (fun _ _ h j => h _))
  have h2 := final_cost w z (fun l j => input (p l j)) (P:=Inputs s.Pos)
    (fun _ _ h l j => h _) ht hb
  refine (h1.join h2).post ?_
  intro x e _ h i
  change Knows (fun y => digitAt i.2.val (numbers s D (matrixReport tags p z y) i.1)) x e
  rcases i with ⟨i|i,j⟩
  · simp only [bin_scalar tags cap]
    exact h.1 i j.val j.isLt
  · simp only [matrix_scalar tags wide]
    exact h.2 i.1 i.2 j.val j.isLt

def size (s : Layout) (d D w : ℕ) := totalCost s d D w + Fintype.card (Output s w)

lemma size_eq (s : Layout) (d D w : ℕ) :
    size s d D w = (s.r+s.r)*(4*s.q)*(w+(w+256*work w)) +
      (s.l*(s.t*(w+work w)+(w+tensorCost D 512 w)+s.b*(2*s.k)*work w) +
      s.b*(w+tensorCost d 5 w)) + ((s.r+s.r)*(4*s.q)+s.b*(s.l*s.a))*w := by
  simp only [size,totalCost,batchCost,foldCost,Output,DensePos,AxisPos,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fin]

#print axioms report_cost
end
end Astra.Cert
