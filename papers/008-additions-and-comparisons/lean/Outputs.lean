import Folding
import Layout
import Embedding
namespace Astra.Cert
noncomputable section
open Classical Finset
variable {X J I : Type} [Fintype I] {P : Pred X} {q w : ℕ}

lemma hash_cost (w : ℕ) (u : I → Fin 4 → Fin q) (f : I → Wire X) (v : Fin 4 × Fin q)
    (cap : ∀ a l, (univ.filter fun i => u i a = l).card ≤ 256)
    (h : ∀ x e, P x e → ∀ i, Knows (f i) x e) :
    Proves P (Known w (fun x => (binTotal u (fun i => f i x) v : ℤ)))
      (w + (w + 256*work w)) := by
  let S := univ.filter fun i => u i v.1 = v.2
  have he : (fun x => (binTotal u (fun i => f i x) v : ℤ)) =
      (fun x => ∑ i ∈ S, (1:ℤ)*valBit (f i x)) := by
    funext x
    simp [S,binTotal,valBit,← sum_filter,filter_filter]
  rw [he]
  have h0 := digit_const (P:=P) w 0
  have hh (x : X) (e : State X) (hx : Both P (Known w (fun _ => 0)) x e)
      (j : I) (_ : j ∈ S) : Known w (fun x => valBit (f j x)) x e := by
    intro i hi
    cases i with
    | zero =>
      have he : (fun x => digitAt 0 (valBit (f j x))) = f j := by
        funext y
        cases f j y <;> decide
      rw [he]
      exact h x e hx.1 j
    | succ i =>
      have he : (fun x => digitAt (i+1) (valBit (f j x))) = fun _ => digitAt (i+1) 0 := by
        funext y
        cases f j y <;> rfl
      rw [he]
      exact hx.2 _ hi
  exact (h0.keep.next (weighted S (fun j x => valBit (f j x)) (fun _ => 1) hh)).weaken
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (cap _ _)) _) _)

variable {s : Layout} {d D : ℕ}
abbrev MatrixBank (s : Layout) (d : ℕ) := Batch s.l s.k s.t s.b s.a d
abbrev AxisPos (s : Layout) := (Fin s.r ⊕ Fin s.r) × (Fin 4 × Fin s.q)
abbrev DensePos (s : Layout) := Fin s.b × Fin s.l × Fin s.a
abbrev Output (s : Layout) (w : ℕ) := (AxisPos s ⊕ DensePos s) × Fin w

def axisAt (i : Fin s.r ⊕ Fin s.r) (j : Fin s.r) : s.Pos :=
  Sum.elim (fun a => (a,j)) (fun b => (j,b)) i

def numbers (s : Layout) (D : ℕ) (z : s.Values) : (AxisPos s ⊕ DensePos s) → ℤ :=
  Sum.elim
    (fun p => ((Sum.elim z.1.1 z.1.2 p.1 p.2).val : ℤ))
    (fun p => multiplier 256 ^ D * (z.2 p.2.1 (p.1,p.2.2)).val)

def unpack (s : Layout) (D w : ℕ) (z : s.Values) : Output s w → Bool :=
  fun i => digitAt i.2.val (numbers s D z i.1)

lemma numbers_inj (s : Layout) (D : ℕ) : Function.Injective (numbers s D) := by
  intro x y he
  apply Prod.ext
  · apply Prod.ext
    · funext i j
      apply Fin.ext
      have hh := congrFun he (.inl (.inl i,j))
      simp only [numbers,Sum.elim_inl] at hh
      exact_mod_cast hh
    · funext i j
      apply Fin.ext
      have hh := congrFun he (.inl (.inr i,j))
      simp only [numbers,Sum.elim_inl,Sum.elim_inr] at hh
      exact_mod_cast hh
  · funext l j
    apply Fin.ext
    have hh := congrFun he (.inr (j.1,l,j.2))
    simp only [numbers,Sum.elim_inr] at hh
    have hm := mul_left_cancel₀ (pow_ne_zero _ (multiplier_pos 256).ne') hh
    exact_mod_cast hm

lemma unpack_inj (s : Layout) (hw : 9 ≤ w)
    (hD : multiplier 256 ^ D * 2^s.v ≤ (2:ℤ)^w) : Function.Injective (unpack s D w) := by
  have hr (z : s.Values) (i) : 0 ≤ numbers s D z i ∧ numbers s D z i < 2^w := by
    cases i with
    | inl p =>
      have hh := (Sum.elim z.1.1 z.1.2 p.1 p.2).isLt
      exact ⟨Int.natCast_nonneg _,by
        change ((Sum.elim z.1.1 z.1.2 p.1 p.2).val : ℤ) < _
        exact_mod_cast hh.trans_le (Nat.pow_le_pow_right (by decide) hw)⟩
    | inr p =>
      have hh : ((z.2 p.2.1 (p.1,p.2.2)).val : ℤ) < 2^s.v := by
        exact_mod_cast (z.2 p.2.1 (p.1,p.2.2)).isLt
      have hp := pow_pos (multiplier_pos 256) D
      exact ⟨mul_nonneg hp.le (Int.natCast_nonneg _),(mul_lt_mul_of_pos_left hh hp).trans_le hD⟩
  intro x y h
  apply numbers_inj s D
  funext i
  exact low_inj (hr x i).1 (hr y i).1 (hr x i).2 (hr y i).2
    (fun j hj => congrFun h (i,⟨j,hj⟩))

#print axioms unpack_inj
end
end Astra.Cert
