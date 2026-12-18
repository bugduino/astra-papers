import LinearCost
namespace Astra.Cert
noncomputable section
open Classical Finset
variable {X J K A B : Type} [Fintype J] [Fintype K] [Fintype A] [Fintype B]
  {w d r : ℕ}

def VectorOK (w : ℕ) (f : J → X → ℤ) := All (fun j => Known w (f j))

def ten (d : ℕ) (a : K → J → ℤ) (y : Fin d → K) (z : Fin d → J) : ℤ :=
  ∏ i, a (y i) (z i)
def transform (a : K → J → ℤ) (f : (Fin d → J) → X → ℤ)
    (y : Fin d → K) (x : X) := ∑ z, ten d a y z * f z x

lemma ten_succ (a : K → J → ℤ) (f : (Fin (d+1) → J) → X → ℤ)
    (y : Fin (d+1) → K) (x : X) :
    transform a f y x = ∑ j, a (y 0) j *
      transform a (fun z => f (Fin.cons j z)) (fun i => y i.succ) x := by
  unfold transform
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => J)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [ten,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mul_assoc]
  rfl

def stepCost (r w : ℕ) := w + r*work w

theorem transform_cost (w : ℕ) (a : K → J → ℤ) (hj : Fintype.card J ≤ r)
    (hk : Fintype.card K ≤ r) (f : (Fin d → J) → X → ℤ) :
    Proves (VectorOK w f) (VectorOK w (transform a f)) (d*r^d*stepCost r w) := by
  induction d with
  | zero =>
    simp only [zero_mul]
    apply trivial_step
    intro x e h y
    have hh : transform a f y = f (fun i => Fin.elim0 i) := by
      funext x
      simp [transform,ten]
      congr
    rw [hh]
    exact h _
  | succ d ih =>
    let g (j : J) := transform a (fun z : Fin d → J => f (Fin.cons j z))
    let P := All (fun j => VectorOK w (g j))
    have h1 : Proves (VectorOK w f) P (Fintype.card J * (d*r^d*stepCost r w)) :=
      parallel _ (fun j => (ih (fun z => f (Fin.cons j z))).pre
        fun x e h i => h (Fin.cons j i))
    have h2 (y : Fin (d+1) → K) : Proves P (Known w (transform a f y)) (stepCost r w) := by
      have hh := dot (P:=P) (w:=w) (fun j => g j (fun i => y i.succ)) (a (y 0))
        (fun x e h j => h j _)
      rw [funext (ten_succ a f y)]
      exact hh.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
    refine (h1.next (parallel _ h2)).weaken ?_
    rw [Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ r*(d*r^d*stepCost r w) + r^(d+1)*stepCost r w :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hj) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _))
      _ = _ := by ring

/-- An arbitrary fixed diagonal between tensor transforms. -/
def sandwichMap (a : A → J → ℤ) (b : K → A → ℤ) (q : (Fin d → A) → ℤ)
    (f : (Fin d → J) → X → ℤ) :=
  transform b (fun z x => q z * transform a f z x)

def tensorCost (d r w : ℕ) := (2*d+1)*r^d*stepCost r w

theorem sandwich_cost (w : ℕ) (a : A → J → ℤ) (b : K → A → ℤ)
    (q : (Fin d → A) → ℤ) (f : (Fin d → J) → X → ℤ)
    (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r) (hk : Fintype.card K ≤ r) (hr : 0 < r) :
    Proves (VectorOK w f) (VectorOK w (sandwichMap a b q f)) (tensorCost d r w) := by
  let y := transform a f
  let z := fun i x => q i * y i x
  have hh (i : Fin d → A) : Proves (VectorOK w y) (Known w (z i)) (stepCost r w) := by
    refine ((scale (y i) w (q i)).pre (R:=VectorOK w y) (fun _ _ h => h i)).weaken ?_
    exact le_trans (b:=work w) (by unfold work; omega)
      ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_add_left _ _))
  refine (((transform_cost w a hj ha f).next (parallel _ hh)).next
    (transform_cost w b ha hk z)).weaken ?_
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold tensorCost
  calc
    _ ≤ d*r^d*stepCost r w + r^d*stepCost r w + d*r^d*stepCost r w := by gcongr
    _ = _ := by ring

#print axioms sandwich_cost
end
end Astra.Cert
