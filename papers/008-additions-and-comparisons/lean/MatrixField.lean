import Distance
import ShortMatrix
namespace Astra
noncomputable section
open Classical Finset
variable {k t b a ell g w : ℕ}

abbrev Line (k t b : ℕ) := Fin (b*(2*k)+t) → Fin (2*t^100)
abbrev Mix (k t b a : ℕ) := (Fin (2*k) × Fin b × Fin a) → Fin (t^100)
abbrev FieldData (k t b a : ℕ) := Line k t b × Line k t b × Mix k t b a

def readLine (c : Line k t b) (i : ℕ) :=
  if h : i < b*(2*k)+t then (c ⟨i,h⟩).val else 0

def checks (z : FieldData k t b a) :=
  localChecks (chirpArray k t b (readLine z.1) (readLine z.2.1)) (gridVector z.2.2)

lemma start_full (l : Fin b) (i : Fin (2*k)) : start k l + i.val < b*(2*k) := by
  have hh := Nat.mul_le_mul_right (2*k) l.isLt
  rw [Nat.succ_mul] at hh
  unfold start
  omega

theorem finite_matrix (ht : 17 ≤ t) (hp : 0 < k) (hk : k ≤ t) (hb : 4*t ≤ b*k)
    (ha : b*a ≤ t) (hg : 0 < g) (hg' : 128*g ≤ b*a) (he : 128*ell*t ≤ b*a*k) :
    ∃ z : FieldData k t b a, Obstruction (checks z) g ell k := by
  obtain ⟨c,d,y,hc,hd,h⟩ := short_matrix ht hp hk hb ha hg hg' he
  let c' : Line k t b := fun i => ⟨c i.val,hc i.val⟩
  let d' : Line k t b := fun i => ⟨d i.val,hd i.val⟩
  have hh : chirpArray k t b (readLine c') (readLine d') = chirpArray k t b c d := by
    funext l i j
    have hi := start_full l i
    simp only [chirpArray,readLine,dif_pos (show start k l+i.val < b*(2*k)+t by omega),
      dif_pos (show start k l+i.val+j.val < b*(2*k)+t by omega),
      dif_pos (show j.val < b*(2*k)+t by omega),c',d']
  refine ⟨(c',d',y),?_⟩
  unfold checks
  dsimp only
  rw [hh]
  exact h

def raw (z : FieldData k t b a) (l : Fin b × Fin a) (i : Fin (2*k)) (j : Fin t) : ℕ :=
  (z.2.2 (i,l)).val * (readLine z.1 (start k l.1+i.val) *
    readLine z.2.1 (start k l.1+i.val+j.val) * readLine z.1 j.val)

def matrixTotal (z : FieldData k t b a) (x : Fin t → Bool) (l : Fin b × Fin a) : ℕ :=
  ∑ j : Fin t, (if x j then 1 else 0) * ∑ i : Fin (2*k), raw z l i j

lemma read_bound (c : Line k t b) (i : ℕ) : readLine c i ≤ 2*t^100 := by
  rw [readLine]
  split
  · exact (Fin.isLt _).le
  · exact Nat.zero_le _

lemma matrix_bound (z : FieldData k t b a) (x : Fin t → Bool) (l : Fin b × Fin a) :
    matrixTotal z x l ≤ t*(2*k)*(2*t^100)^4 := by
  have hr (i : Fin (2*k)) (j : Fin t) : raw z l i j ≤ (2*t^100)^4 := by
    have hc : (z.2.2 (i,l)).val ≤ 2*t^100 := (Fin.isLt _).le.trans (by omega)
    rw [show (2*t^100)^4 = (2*t^100)*(2*t^100*(2*t^100)*(2*t^100)) by ring]
    exact Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.mul_le_mul (read_bound _ _)
      (read_bound _ _)) (read_bound _ _))
  have hs (j : Fin t) : (if x j then 1 else 0) * (∑ i, raw z l i j) ≤ (2*k)*(2*t^100)^4 := by
    split
    · rw [one_mul]
      simpa using sum_le_card_nsmul univ (fun i => raw z l i j) _ (fun i _ => hr i j)
    · simp
  simpa only [smul_eq_mul,card_univ,Fintype.card_fin,mul_assoc] using
    sum_le_card_nsmul univ (fun j => (if x j then 1 else 0) * ∑ i, raw z l i j) _ (fun j _ => hs j)

def matrix_reading (z : FieldData k t b a) (fit : t*(2*k)*(2*t^100)^4 < 2^w) :
    Reading (Fin t) (checks z) (Fintype.card (Fin b × Fin a)*w) := by
  unfold checks localChecks
  apply counters _ (matrixTotal z) (fun x l => (matrix_bound z x l).trans_lt fit)
  intro x l
  simp [matrixTotal,form,word,localRow,gridVector,chirpArray,raw]

#print axioms matrix_reading
#print axioms finite_matrix
end
end Astra
