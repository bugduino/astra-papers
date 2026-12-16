import Arithmetic

/-!
The quotient field, implemented using coefficient vectors of degree
strictly below the chosen monic modulus. The interpretation in
AdjoinRoot is used solely in proofs of the field laws.
-/
namespace Hazard.Build.BinaryField

structure Modulus where
  d : ℕ
  hd : 0 < d
  f : Word d
  hf : (poly f).natDegree = d
  hr : Irreducible (poly f)

structure Elem (m : Modulus) where
  raw : Word m.d
  small : (poly raw).natDegree < m.d

namespace Elem
variable {m : Modulus}

instance (m : Modulus) : Fact (Irreducible (poly m.f)) := ⟨m.hr⟩

instance : DecidableEq (Elem m) := fun x y =>
  decidable_of_iff (x.raw = y.raw) (by cases x; cases y; simp)

instance : Zero (Elem m) := ⟨⟨0,by rw [poly_zero,Polynomial.natDegree_zero]; exact m.hd⟩⟩
instance : One (Elem m) := ⟨⟨unit _,by rw [poly_unit,Polynomial.natDegree_one]; exact m.hd⟩⟩
instance : Add (Elem m) := ⟨fun x y => ⟨plus m.f x.raw y.raw,(plus_spec _ _ _ m.hd m.hf).1⟩⟩
instance : Mul (Elem m) := ⟨fun x y => ⟨times m.f x.raw y.raw,(times_spec _ _ _ m.hd m.hf).1⟩⟩
instance : Inv (Elem m) := ⟨fun x => ⟨invert m.f x.raw,(inverse_spec m.f _ m.hd m.hf).1⟩⟩
instance : Neg (Elem m) := ⟨id⟩

noncomputable def eval (x : Elem m) := val m.f x.raw

theorem inj : Function.Injective (eval (m:=m)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  obtain rfl := unique m.f x y m.hf hx hy h
  rfl

theorem onto : Function.Surjective (eval (m:=m)) := by
  intro x
  obtain ⟨y,hy,he⟩ := surj m.f m.hd m.hf x
  exact ⟨⟨y,hy⟩,he⟩

@[simp] theorem eval_zero : eval (0 : Elem m) = 0 := by
  change AdjoinRoot.mk _ (poly (0 : Word m.d)) = _
  rw [poly_zero,map_zero]
@[simp] theorem eval_one : eval (1 : Elem m) = 1 := by
  change AdjoinRoot.mk _ (poly (unit m.d)) = _
  rw [poly_unit,map_one]
@[simp] theorem eval_plus (x y : Elem m) : eval (x+y) = eval x + eval y :=
  (plus_spec _ _ _ m.hd m.hf).2
@[simp] theorem eval_times (x y : Elem m) : eval (x*y) = eval x * eval y :=
  (times_spec _ _ _ m.hd m.hf).2
@[simp] theorem eval_invert (x : Elem m) : eval x⁻¹ = (eval x)⁻¹ :=
  (inverse_spec m.f _ m.hd m.hf).2

theorem twice (x : Elem m) : eval x + eval x = 0 := by
  have h : poly x.raw + poly x.raw = 0 := by
    ext i
    rw [Polynomial.coeff_add,Polynomial.coeff_zero]
    exact (by decide : ∀ a : Bit, a + a = 0) _
  unfold eval val
  rw [← map_add,h,map_zero]

instance : Field (Elem m) where
  add_assoc a b c := inj (by simp [add_assoc])
  zero_add a := inj (by simp)
  add_zero a := inj (by simp)
  add_comm a b := inj (by simp [add_comm])
  neg_add_cancel a := inj (by rw [eval_plus,eval_zero]; exact twice a)
  mul_assoc a b c := inj (by simp [mul_assoc])
  one_mul a := inj (by simp)
  mul_one a := inj (by simp)
  mul_comm a b := inj (by simp [mul_comm])
  left_distrib a b c := inj (by simp [mul_add])
  right_distrib a b c := inj (by simp [add_mul])
  zero_mul a := inj (by simp)
  mul_zero a := inj (by simp)
  exists_pair_ne := ⟨0,1,fun h => by simpa using congrArg eval h⟩
  mul_inv_cancel a h := inj (by
    have hh : eval a ≠ 0 := fun g => h (inj (g.trans eval_zero.symm))
    rw [eval_times,eval_invert,eval_one,mul_inv_cancel₀ hh])
  inv_zero := inj (by rw [eval_invert,eval_zero,inv_zero])
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _

def wrap (m : Modulus) (w : Word m.d) : Elem m :=
  if h : w (Fin.last m.d) = 0 then ⟨w,(low w m.hd).mp h⟩ else 0

def entries (m : Modulus) : List (Elem m) :=
  ((list m.d).map (wrap m)).dedup

theorem mem_entries (x : Elem m) : x ∈ entries m := by
  rw [entries,List.mem_dedup]
  refine List.mem_map.mpr ⟨x.raw,all _,?_⟩
  rw [wrap,dif_pos ((low x.raw m.hd).mpr x.small)]

instance : Fintype (Elem m) := Fintype.ofList (entries m) mem_entries

theorem card (m : Modulus) : Fintype.card (Elem m) = 2^m.d := by
  let pb := AdjoinRoot.powerBasis m.hr.ne_zero
  letI : Fintype (AdjoinRoot (poly m.f)) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  rw [Fintype.card_congr (Equiv.ofBijective eval ⟨inj,onto⟩),
    Module.card_eq_pow_finrank (K:=Bit),pb.finrank]
  rw [show pb.dim = m.d from (AdjoinRoot.powerBasis_dim m.hr.ne_zero).trans m.hf]
  simp [Bit,ZMod.card]

/-- The selected modulus uses no existential witness at runtime. -/
def modulus (u : ℕ) : Modulus :=
  let d := width u
  have hd : 0 < d := Nat.succ_pos _
  let v := search d
  have hv : v.isSome := by
    obtain ⟨w,hs,_⟩ := found hd
    exact (show v = some w from hs) ▸ (by simp)
  have he : search d = some (v.get hv) := (Option.some_get hv).symm
  have hg := (irreducible_test _ hd).mp (List.find?_some he)
  ⟨d,hd,v.get hv,hg.1,hg.2⟩

theorem dimension (u : ℕ) (hu : 0 < u) :
    u < Fintype.card (Elem (modulus u)) ∧ Fintype.card (Elem (modulus u)) ≤ 2*u := by
  rw [card]
  exact interval hu

/-- Count the full quotient-pair trials, also allowing a multiplication
per potential inverse. The charge below is for trial pairs. -/
theorem trial_bound (u : ℕ) (hu : 0 < u) :
    let d := (modulus u).d
    (quotientPairs d).length * ((list d).length+1) ≤ (4*u)^2 * (4*u+1) := by
  have h : (list (modulus u).d).length ≤ 4*u := by
    rw [length,pow_succ]
    have hi := (interval hu).2
    change 2^width u * 2 ≤ 4*u
    omega
  simp only [quotientPairs,List.length_product,sq]
  gcongr

#guard (entries (modulus 2)).length == 4
#guard (let K := Elem (modulus 2)
        let x : K := wrap _ (fun i => if i.val = 1 then 1 else 0)
        decide (x ≠ 0 ∧ x * x⁻¹ = 1))

#print axioms modulus
#print axioms card
#print axioms dimension

end Elem
end Hazard.Build.BinaryField
