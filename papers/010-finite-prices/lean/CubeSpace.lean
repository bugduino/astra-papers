import CubeFactory
import PublicTest
namespace Astra.Finite.Cubic
noncomputable section
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096
open Classical Finset
variable {i N : ℕ}

abbrev X (i : ℕ) := Header (M i) (d i) (L i) (t i) (Addresses (v i) (b i) (a i))
abbrev D (i : ℕ) := Fixed.Labels i ⊕ Row (q i) (b i) (a i)
abbrev P (i : ℕ) := Prefix (Fixed.Labels i) (q i) (b i) (a i) (d i)
abbrev U (i : ℕ) := Fin (2048*M i)
abbrev I (i : ℕ) := Fin (M i)
abbrev T (i N : ℕ) := Fin (N - (M i + 2048*M i + Fintype.card (P i)))
abbrev J (i N : ℕ) := Layout (I i) (U i) (P i) (T i N)
def H (i : ℕ) := max 1 (2^d i)
lemma mp (i) : 0 < M i := Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (vp _) _)
lemma high (i) : s i ≤ v i := by
  have hh := gap i
  have he := Nat.le_mul_of_pos_left (s i^2) (Nat.two_pow_pos 80)
  exact (Nat.le_self_pow (by decide) _).trans (he.trans hh)
lemma room (i) : d i ≤ M i ∧ 2*(d i*L i + 1) ≤ M i := by
  have hh := high i
  have hl := lower i
  have hv := vp i
  have hvv := Nat.le_self_pow (by decide : 3 ≠ 0) (v i)
  have he : s i * L i ≤ v i^3 := by
    refine le_trans (Nat.mul_le_mul hh (hl.le.trans hh)) ?_
    rw [←pow_two]
    exact Nat.pow_le_pow_right hv (by decide)
  unfold d M; rw [mul_assoc 4096]; omega
lemma fields (i) : q i*b i*a i*d i = steps i := by
  have eq := congrArg (fun x => x*v i^2) (ratio i)
  unfold q b a d steps
  ring_nf at eq ⊢; omega
lemma report (i) : 2*Fintype.card (P i) ≤ M i := by
  have ht := fields i
  rw [Fintype.card_sum,Fintype.card_prod,Fixed.number,dist]
  simp only [Row,Fintype.card_prod,Fintype.card_fin]
  unfold M; unfold steps at ht
  ring_nf at ht ⊢; omega
lemma rows (i) : Fintype.card (D i) ≤ M i := by
  have hh := report i
  have hd : 1 ≤ d i := Nat.mul_pos (by decide) (sp _)
  simp only [D,P,Prefix,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hh ⊢
  have := Nat.le_mul_of_pos_right (b i*(q i*a i)) hd
  omega
lemma header (i) : Fintype.card (X i) ≤ 2^(2048*M i) := by
  rw [Fintype.card_prod,Moment.prefix_count,Fintype.card_fun,Fintype.card_fin]
  simp only [Addresses,Fintype.card_prod,Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (logt i).2 _) _)) ?_
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hh := Moment.prefix_width (M i) (d i) (L i)
  have hl := (room i).2
  have eq := congrArg (fun x => x*v i^2) (ratio i)
  have he : s i*5*100*(2*v i*(b i*a i)) ≤ M i := by
    unfold b a M
    ring_nf at eq ⊢; omega
  simp only [mul_assoc] at he ⊢
  omega
lemma limits (i) : Limits (Fintype.card (I i)) (Fintype.card (P i)) (Fixed.dist i)
    (E i) (R i) (g i) (steps i) (r i) (r i) := by
  rw [Fintype.card_fin,dist]
  have sm : g i ≤ steps i := by
    have hl := (gap i)
    have h1 : E i ≤ v i := by
      have hh := ratio i
      have he := Nat.le_mul_of_pos_left (E i) (Nat.mul_pos (Nat.two_pow_pos 80) (pow_pos (sp i) 2))
      omega
    have hh := Nat.mul_le_mul_right (v i) h1
    have h2 := Nat.pow_le_pow_right (vp i) (by decide : 2 ≤ 3)
    unfold g R steps; ring_nf at hh ⊢; omega
  constructor
  · unfold M; omega
  · exact (scale i).gp
  · exact ep _
  · exact le_rfl
  · exact le_rfl
  · unfold r M; omega
  · unfold M r steps; ring_nf; omega
  · have := report i
    unfold r M steps at *; omega
lemma full (space : 4096*M i ≤ N) :
    Fintype.card (J i N) = N ∧ 5*M i+1 ≤ Fintype.card (T i N) := by
  have := report i
  have := mp i
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  simp only [I,U,T,Fintype.card_fin]; omega
end
end Astra.Finite.Cubic
