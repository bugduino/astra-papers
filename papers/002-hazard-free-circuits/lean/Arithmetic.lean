import BinaryField

/-!
Arithmetic on finite binary coefficient vectors. Exhaustive quotient
and remainder search is sufficient for polynomial dependence on the
size of the field. No operations on an abstract field are performed
by the search. The proof interprets each result in the quotient.
-/
namespace Hazard.Build.BinaryField
open Polynomial Finset
variable {d : ℕ}

noncomputable def val (f x : Word d) := AdjoinRoot.mk (poly f) (poly x)

def prodBit (x y : Word d) (i : ℕ) :=
  ∑ p ∈ antidiagonal i, bit x p.1 * bit y p.2

theorem prod_eq (x y : Word d) (i : ℕ) :
    prodBit x y i = (poly x * poly y).coeff i := by
  simp only [prodBit,coeff_mul,coeff_bit]

def good (f : Word d) (a : ℕ → Bit) (t : Word d × Word d) : Bool :=
  decide (t.1 (Fin.last d) = 0) &&
    (List.finRange (2*d+1)).all fun i =>
      decide (a i.val = bit t.1 i.val + prodBit f t.2 i.val)

def quotientPairs (d : ℕ) := list d ×ˢ list d

def select (f : Word d) (a : ℕ → Bit) : Word d :=
  (((quotientPairs d).find? (good f a)).getD (0,0)).1

theorem low (x : Word d) (hd : 0 < d) :
    x (Fin.last d) = 0 ↔ (poly x).natDegree < d := by
  have he : (poly x).coeff d = x (Fin.last d) := by
    rw [coeff_bit,bit,dif_pos (Nat.lt_succ_self _)]
    rfl
  constructor
  · intro h
    have hl := degree_le x
    by_contra hb
    have e : (poly x).natDegree = d := by omega
    have ne : poly x ≠ 0 := by intro z; simp [z] at e; omega
    have H : (poly x).coeff d = (poly x).leadingCoeff := by
      simpa only [e] using (coeff_natDegree (p := poly x))
    exact leadingCoeff_ne_zero.mpr ne (H.symm.trans (he.trans h))
  · intro h
    exact he.symm.trans (coeff_eq_zero_of_natDegree_lt h)

theorem good_eq (f r q : Word d) (a : ℕ → Bit) (p : Bit[X]) (hd : 0 < d)
    (hp : p.natDegree ≤ 2*d) (h : ∀ i, a i = p.coeff i) :
    good f a (r,q) = true ↔ (poly r).natDegree < d ∧ p = poly r + poly f * poly q := by
  simp only [good,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,
    List.mem_finRange,forall_const,h,prod_eq,← coeff_bit,← coeff_add,low r hd]
  apply and_congr_right
  intro _
  constructor
  · intro H
    ext i
    by_cases hi : i < 2*d+1
    · exact H ⟨i,hi⟩
    have b := natDegree_add_le (poly r) (poly f * poly q)
    have c := natDegree_mul_le (p := poly f) (q := poly q)
    have := degree_le f
    have := degree_le q
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · intro e i
    rw [e]

theorem usable (f : Word d) (a : ℕ → Bit) (p : Bit[X]) (hd : 0 < d)
    (hf : (poly f).natDegree = d) (hp : p.natDegree ≤ 2*d) (h : ∀ i, a i = p.coeff i) :
    ∃ t ∈ quotientPairs d, good f a t = true := by
  let r := p % poly f
  let q := p / poly f
  have he : r + poly f * q = p := EuclideanDomain.mod_add_div _ _
  have hr : r.natDegree < d :=
    (natDegree_mod_lt p (show (poly f).natDegree ≠ 0 by omega)).trans_eq hf
  have hq : q.natDegree ≤ d := by
    by_cases hz : q = 0
    · simp [hz]
    have hn : poly f ≠ 0 := by intro z; simp [z] at hf; omega
    have hu := natDegree_sub_le p r
    rw [show p - r = poly f * q from sub_eq_iff_eq_add'.mpr he.symm,natDegree_mul hn hz] at hu
    omega
  let x : Word d := fun i => r.coeff i.val
  let y : Word d := fun i => q.coeff i.val
  refine ⟨(x,y),List.mem_product.mpr ⟨all x,all y⟩,?_⟩
  rw [good_eq _ _ _ a p hd hp h]
  rw [show poly x = r from from_coeff r hr.le, show poly y = q from from_coeff q hq]
  exact ⟨hr,he.symm⟩

theorem select_spec (f : Word d) (a : ℕ → Bit) (p : Bit[X]) (hd : 0 < d)
    (hf : (poly f).natDegree = d) (hp : p.natDegree ≤ 2*d) (h : ∀ i, a i = p.coeff i) :
    (poly (select f a)).natDegree < d ∧ val f (select f a) = AdjoinRoot.mk (poly f) p := by
  unfold select
  cases e : (quotientPairs d).find? (good f a) with
  | none =>
    obtain ⟨x,hx,he⟩ := usable f a p hd hf hp h
    exact False.elim (List.find?_eq_none.mp e x hx he)
  | some t =>
    obtain ⟨r,q⟩ := t
    obtain ⟨hr,he⟩ := (good_eq f r q a p hd hp h).mp (List.find?_some e)
    refine ⟨hr,?_⟩
    rw [he,map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero]
    rfl

def plus (f x y : Word d) := select f (fun i => bit x i + bit y i)
def times (f x y : Word d) := select f (prodBit x y)

theorem plus_spec (f x y : Word d) (hd : 0 < d) (hf : (poly f).natDegree = d) :
    (poly (plus f x y)).natDegree < d ∧ val f (plus f x y) = val f x + val f y := by
  have hp := (natDegree_add_le (poly x) (poly y)).trans (max_le (degree_le x) (degree_le y))
  have h := select_spec f (fun i => bit x i + bit y i) (poly x + poly y) hd hf
    (by omega) (by simp [coeff_bit])
  rw [map_add] at h
  exact h

theorem times_spec (f x y : Word d) (hd : 0 < d) (hf : (poly f).natDegree = d) :
    (poly (times f x y)).natDegree < d ∧ val f (times f x y) = val f x * val f y := by
  have hp := natDegree_mul_le.trans (Nat.add_le_add (degree_le x) (degree_le y))
  have h := select_spec f (prodBit x y) (poly x * poly y) hd hf
    (by omega) (prod_eq x y)
  rw [map_mul] at h
  exact h

theorem surj (f : Word d) (hd : 0 < d) (hf : (poly f).natDegree = d)
    (x : AdjoinRoot (poly f)) : ∃ w, (poly w).natDegree < d ∧ val f w = x := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have hr := (natDegree_mod_lt p (show (poly f).natDegree ≠ 0 by omega)).trans_eq hf
  refine ⟨fun i => (p % poly f).coeff i.val,?_⟩
  unfold val
  rw [from_coeff _ hr.le]
  have h := congrArg (AdjoinRoot.mk (poly f)) (EuclideanDomain.mod_add_div p (poly f))
  rw [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] at h
  exact ⟨hr,h⟩

theorem unique (f x y : Word d) (hf : (poly f).natDegree = d)
    (hx : (poly x).natDegree < d) (hy : (poly y).natDegree < d)
    (h : val f x = val f y) : x = y := by
  have e : poly x = poly y := by
    by_contra he
    have hu := natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp h) (sub_ne_zero.mpr he)
    have := natDegree_sub_le (poly x) (poly y)
    omega
  funext i
  have hc := congrArg (fun p : Bit[X] => p.coeff i.val) e
  simpa only [coeff_bit,bit,dif_pos i.isLt] using hc

def unit (d : ℕ) : Word d := fun i => if i.val = 0 then 1 else 0

theorem poly_unit (d : ℕ) : poly (unit d) = 1 :=
  (show poly (unit d) = poly (fun i : Fin (d+1) => (1 : Bit[X]).coeff i) by
    apply congrArg poly
    funext i
    rw [unit,coeff_one]).trans (from_coeff 1 (by simp))

theorem poly_zero (d : ℕ) : poly (0 : Word d) = 0 :=
  (show poly (0 : Word d) = poly (fun i : Fin (d+1) => (0 : Bit[X]).coeff i) by
    simp [Pi.zero_def]).trans (from_coeff 0 (by simp))

def isInverse (f x y : Word d) :=
  decide (y (Fin.last d) = 0) && decide (times f x y = unit d)

def invert (f x : Word d) := ((list d).find? (isInverse f x)).getD 0

theorem inverse_spec (f x : Word d) [Fact (Irreducible (poly f))]
    (hd : 0 < d) (hf : (poly f).natDegree = d) :
    (poly (invert f x)).natDegree < d ∧ val f (invert f x) = (val f x)⁻¹ := by
  have one : val f (unit d) = 1 := by rw [val,poly_unit,map_one]
  unfold invert
  cases h : (list d).find? (isInverse f x) with
  | none =>
    have zero : val f x = 0 := by
      by_contra hn
      obtain ⟨w,hw,he⟩ := surj f hd hf (val f x)⁻¹
      have hh := List.find?_eq_none.mp h w (all _)
      apply hh
      rw [isInverse,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,low _ hd]
      have ht := times_spec f x w hd hf
      refine ⟨hw,unique _ _ _ hf ht.1 (by rwa [poly_unit,natDegree_one]) ?_⟩
      rw [ht.2,one,he,mul_inv_cancel₀ hn]
    simp only [Option.getD_none,val,poly_zero,natDegree_zero,map_zero]
    exact ⟨hd,by rw [show AdjoinRoot.mk (poly f) (poly x) = 0 from zero,inv_zero]⟩
  | some w =>
    have hh := List.find?_some h
    rw [isInverse,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,low _ hd] at hh
    have H := (times_spec f x w hd hf).2
    rw [hh.2,one] at H
    exact ⟨hh.1,eq_inv_of_mul_eq_one_right H.symm⟩

#print axioms invert
#print axioms inverse_spec

end Hazard.Build.BinaryField
