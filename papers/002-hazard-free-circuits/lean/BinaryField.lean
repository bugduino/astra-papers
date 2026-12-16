import Factory

/-!
Trial factorization over the two-element field. The executable search
works on coefficient vectors, and never needs a precomputed field
table. A product is checked through all 2d+1 coefficients, including
the ones above the candidate degree. Both factors must be nonconstant.
-/
namespace Hazard.Build.BinaryField
open Polynomial Finset
variable {d : ℕ}

abbrev Bit := ZMod 2
abbrev Word (d : ℕ) := Fin (d+1) → Bit

def list (d : ℕ) : List (Word d) := functions [0,1] 0 (List.finRange (d+1))

theorem all (w : Word d) : w ∈ list d :=
  functions_full _ (by decide : ∀ b : Bit, b ∈ [0,1]) List.mem_finRange w

theorem length (d : ℕ) : (list d).length = 2^(d+1) := by
  rw [list,functions_length,List.length_finRange]
  rfl

noncomputable def poly (w : Word d) : Bit[X] :=
  Hash.namePoly Bit (univ.filter fun i => w i ≠ 0)

def bit (w : Word d) (i : ℕ) : Bit := if h : i < d+1 then w ⟨i,h⟩ else 0

theorem degree_le (w : Word d) : (poly w).natDegree ≤ d :=
  (Hash.name_bound _).trans (by omega)

theorem coeff_bit (w : Word d) (i : ℕ) : (poly w).coeff i = bit w i := by
  have h := degree_le w
  unfold bit
  split
  next hi =>
    rw [poly,Hash.name_bit _ (⟨i,hi⟩ : Fin (d+1))]
    simp only [mem_filter,mem_univ,true_and]
    exact (by decide : ∀ b : Bit, (if b ≠ 0 then 1 else 0) = b) _
  next => exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem from_coeff (p : Bit[X]) (h : p.natDegree ≤ d) :
    poly (d:=d) (fun i => p.coeff i) = p := by
  ext i
  rw [coeff_bit,bit]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def nonconstant (w : Word d) : Bool :=
  (List.finRange (d+1)).any fun i => decide (0 < i.val ∧ w i ≠ 0)

theorem positive (w : Word d) : nonconstant w = true ↔ 0 < (poly w).natDegree := by
  rw [nonconstant,List.any_eq_true]
  simp only [List.mem_finRange,decide_eq_true_iff,true_and]
  constructor
  · rintro ⟨i,h,he⟩
    exact h.trans_le (le_natDegree_of_ne_zero (by simpa [coeff_bit,bit,i.isLt] using he))
  · intro h
    let j : Fin (d+1) := ⟨_,Nat.lt_succ_of_le (degree_le w)⟩
    refine ⟨j,h,?_⟩
    have ne : poly w ≠ 0 := by intro e; simp [e] at h
    have hn : (poly w).coeff (poly w).natDegree = (poly w).leadingCoeff := coeff_natDegree
    rw [coeff_bit,bit,dif_pos j.isLt] at hn
    exact hn.trans_ne (leadingCoeff_ne_zero.mpr ne)

def matchesProduct (w u v : Word d) : Bool :=
  (List.finRange (2*d+1)).all fun i =>
    decide (bit w i.val = ∑ p ∈ antidiagonal i.val, bit u p.1 * bit v p.2)

theorem product_eq (w u v : Word d) :
    matchesProduct w u v = true ↔ poly w = poly u * poly v := by
  simp only [matchesProduct,List.all_eq_true,List.mem_finRange,decide_eq_true_iff,
    forall_const,← coeff_bit,← coeff_mul]
  constructor
  · intro h
    ext i
    by_cases hi : i < 2*d+1
    · exact h ⟨i,hi⟩
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_le w) (by omega))]
    exact (coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans_lt (lt_of_le_of_lt
        (Nat.add_le_add (degree_le u) (degree_le v)) (by omega)))).symm
  · intro h i
    rw [h]

def accepts (w : Word d) : Bool :=
  decide (w (Fin.last d) ≠ 0) &&
    (list d).all fun u => (list d).all fun v =>
      !(nonconstant u && nonconstant v && matchesProduct w u v)

theorem irreducible_test (w : Word d) (hd : 0 < d) :
    accepts w = true ↔ (poly w).natDegree = d ∧ Irreducible (poly w) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,
    all,forall_const,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,positive,product_eq]
  have hw : w (Fin.last d) = (poly w).coeff d := by
    rw [coeff_bit,bit,dif_pos (Nat.lt_succ_self _)]
    rfl
  constructor
  · rintro ⟨hl,good⟩
    rw [hw] at hl
    have e : (poly w).natDegree = d := le_antisymm (degree_le _) (le_natDegree_of_ne_zero hl)
    have hne : poly w ≠ 0 := by intro h; simp [h] at hl
    refine ⟨e,irreducible_iff.mpr ⟨not_isUnit_of_natDegree_pos _ (by omega),?_⟩⟩
    intro f g he
    have hf : f ≠ 0 := by intro h; simp [h] at he; contradiction
    have hg : g ≠ 0 := by intro h; simp [h] at he; contradiction
    have sum : f.natDegree + g.natDegree = d := by rw [← natDegree_mul hf hg,← he,e]
    by_cases h : 0 < f.natDegree
    · by_cases j : 0 < g.natDegree
      · exfalso
        have hn := good (fun i => f.coeff i.val) (fun i => g.coeff i.val)
        rw [from_coeff (d:=d) f (by omega),from_coeff (d:=d) g (by omega)] at hn
        exact hn ⟨⟨h,j⟩,he⟩
      · right
        rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree hg,show g.natDegree = 0 by omega]
        rfl
    · left
      rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree hf,show f.natDegree = 0 by omega]
      rfl
  · rintro ⟨e,h⟩
    constructor
    · have hc : (poly w).coeff d = (poly w).leadingCoeff := by
        simpa only [e] using (coeff_natDegree (p := poly w))
      rw [hw,hc]
      exact leadingCoeff_ne_zero.mpr h.ne_zero
    · rintro u v ⟨⟨hu,hv⟩,he⟩
      rcases h.isUnit_or_isUnit he with a|a
      · exact not_isUnit_of_natDegree_pos _ hu a
      · exact not_isUnit_of_natDegree_pos _ hv a

def search (d : ℕ) := (list d).find? accepts

theorem exists_good (hd : 0 < d) : ∃ w : Word d, accepts w = true := by
  let K := GaloisField 2 d
  obtain ⟨a,h⟩ := Field.exists_primitive_element (ZMod 2) K
  let p := minpoly (ZMod 2) a
  have he : p.natDegree = d :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) a).mp h).trans
      (GaloisField.finrank 2 hd.ne')
  refine ⟨fun i => p.coeff i.val,?_⟩
  rw [irreducible_test _ hd,from_coeff p he.le]
  exact ⟨he,minpoly.irreducible (IsIntegral.of_finite _ _)⟩

theorem found (hd : 0 < d) :
    ∃ w, search d = some w ∧ (poly w).natDegree = d ∧ Irreducible (poly w) := by
  obtain ⟨u,hu⟩ := exists_good hd
  cases e : search d with
  | none => exact False.elim (List.find?_eq_none.mp e u (all _) hu)
  | some w => exact ⟨w,rfl,(irreducible_test w hd).mp (List.find?_some e)⟩

theorem size (w : Word d) (hd : 0 < d) (h : search d = some w) :
    Nat.card (AdjoinRoot (poly w)) = 2^d := by
  obtain ⟨he,hr⟩ := (irreducible_test w hd).mp (List.find?_some h)
  let pb := AdjoinRoot.powerBasis hr.ne_zero
  letI : Fintype (AdjoinRoot (poly w)) :=
    Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=Bit),pb.finrank]
  rw [show pb.dim = d from (AdjoinRoot.powerBasis_dim hr.ne_zero).trans he]
  simp [Bit,ZMod.card]

/-- The full set of possible coefficient products in the exhaustive
search. Short-circuiting the Boolean tests can skip some of these. -/
def trials (d : ℕ) :=
  (list d).length^3 * ∑ i ∈ range (2*d+1), (antidiagonal i).card

def width (u : ℕ) := Nat.log 2 u + 1

theorem interval {u : ℕ} (h : 0 < u) : u < 2^width u ∧ 2^width u ≤ 2*u := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) u,?_⟩
  rw [width,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 h.ne')

theorem trials_bound {u : ℕ} (h : 0 < u) :
    trials (width u) ≤ (4*u)^3 * (4*u+1)^2 := by
  obtain ⟨_,hi⟩ := interval h
  have ha : width u ≤ 2*u := (Nat.lt_two_pow_self (n:=width u)).le.trans hi
  unfold trials
  rw [length,pow_succ 2 (width u)]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) ?_
  have he : ∑ i ∈ range (2*width u+1), (antidiagonal i).card ≤
      ∑ _i ∈ range (2*width u+1), (2*width u+1) := by
    refine sum_le_sum (fun i hi => ?_)
    rw [Finset.Nat.card_antidiagonal]
    exact mem_range.mp hi
  simp only [sum_const,card_range,smul_eq_mul] at he
  rw [sq (4*u+1)]
  exact he.trans (Nat.mul_le_mul (by omega) (by omega))

theorem construct {u : ℕ} (h : 0 < u) :
    ∃ w, search (width u) = some w ∧ Irreducible (poly w) ∧
      u < Nat.card (AdjoinRoot (poly w)) ∧ Nat.card (AdjoinRoot (poly w)) ≤ 2*u ∧
      trials (width u) ≤ (4*u)^3 * (4*u+1)^2 := by
  obtain ⟨w,hs,_,hr⟩ := found (Nat.succ_pos (Nat.log 2 u))
  have card := size w (Nat.succ_pos _) hs
  obtain ⟨a,b⟩ := interval h
  exact ⟨w,hs,hr,a.trans_eq card.symm,card.le.trans b,trials_bound h⟩

#guard (search 3).map (fun w => (List.finRange 4).map (fun i => (w i).val)) == some [1,0,1,1]
#print axioms search
#print axioms construct

end Hazard.Build.BinaryField
