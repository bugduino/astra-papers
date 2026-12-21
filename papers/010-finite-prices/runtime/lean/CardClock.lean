import Selectors
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {α : Type} {Γ : Ctx α} {m q k u N B d l r i j : α → ℕ}

lemma bitsValue (n : ℕ) : Walk.bits n = 184*(2^n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Walk.bits,ih,pow_succ]
    have := Nat.two_pow_pos n
    omega

lemma Fast.start (hm : Fast Γ m) (hd : Fast Γ d) (hl : Fast Γ l) :
    Fast Γ (fun x => Moment.startBits (m x) (d x) (l x)) := by
  have t := ((hd.mul hl).add (.num 1))
  have p := (Fast.num 2).power (t.log.add (.num 1)) t.bits
  apply (((Fast.num 184).mul (p.sub (.num 1))).add ((Fast.num 1840).mul hm)).congr
  intro x; unfold Moment.startBits Walk.lev; rw [bitsValue]

lemma Small.start (sm : Small Γ m) (s : Small Γ (fun x => d x*l x)) :
    Small Γ (fun x => Moment.startBits (m x) (d x) (l x)) :=
  (((Small.num 368).mul (s.add (.num 1))).add ((Small.num 1840).mul sm)).mono
    fun _ => Moment.prefix_width ..

lemma Fast.headCount {J : α → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)] (hm : Fast Γ m)
    (hd : Fast Γ d) (hl : Fast Γ l) (ht : Fast Γ u)
    (ha : Fast Γ (fun x => Fintype.card (J x)))
    (sm : Small Γ m) (s : Small Γ (fun x => d x*l x))
    (sa : Small Γ (fun x => Fintype.card (J x))) :
    Fast Γ (fun x => Fintype.card (Header (m x) (d x) (l x) (u x) (J x))) := by
  apply (((Fast.num 2).power (hm.start hd hl) (sm.start s)).mul
    ((ht.pow 100).power ha sa)).congr
  intro x
  rw [Fintype.card_prod,Moment.prefix_count,Fintype.card_fun,Fintype.card_fin]

def ampSize (t d : ℕ) := (t+(3+t))*d + (2+t)*(d*(d-1)/2)
lemma ampLaw (t d : ℕ) : Fintype.card (Amps (2^t) d) = 2^ampSize t d := by
  let f (z : ℕ) := (t+(3+t)) + (2+t)*(d-1-z)
  have he (z : Fin d) : Fintype.card (Fin (level (2^t) z)) = 2^(f z.val) := by
    rw [Fintype.card_fin,level,U]
    change 2^t*((2^2*2^t)^(d-(z.val+1))*(2^3*2^t)) = _
    rw [←pow_add,←pow_add,←pow_mul,←pow_add,←pow_add]
    apply congrArg (fun n : ℕ => (2:ℕ)^n)
    unfold f
    rw [show d-(z.val+1)=d-1-z.val by omega]
    omega
  rw [Fintype.card_pi]
  simp_rw [he]
  rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range f]
  apply congrArg (fun n : ℕ => (2:ℕ)^n)
  unfold f ampSize
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←Finset.mul_sum,
    sum_range_reflect (fun j => j),sum_range_id,mul_comm d (t+(3+t))]

def rawCount (m q t d : ℕ) :=
  (m^d*2^m) * ((2^t*U (2^t) d 0)^q * (2^ampSize t d * (2^t)^m))

lemma rawLaw (I D : Type) [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D] (t d : ℕ) :
    Fintype.card (Sample I D (2^t) d) = rawCount (Fintype.card I) (Fintype.card D) t d := by
  unfold rawCount
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,ampLaw]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

lemma Fast.raw (hm : Fast Γ m) (hq : Fast Γ q) (ht : Fast Γ u) (hd : Fast Γ d)
    (sm : Small Γ m) (sq : Small Γ q) (st : Small Γ u) (sd : Small Γ d) :
    Fast Γ (fun x => rawCount (m x) (q x) (u x) (d x)) := by
  have fa := (((ht.add ((Fast.num 3).add ht)).mul hd).add
    (((Fast.num 2).add ht).mul ((hd.mul (hd.sub (.num 1))).div (.num 2))))
  have sa : Small Γ (fun x => ampSize (u x) (d x)) := by
    apply (((st.add ((Small.num 3).add st)).mul sd).add
      (((Small.num 2).add st).mul (sd.mul sd))).mono
    intro x; unfold ampSize
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))) _
  have t := (Fast.num 2).power ht st
  have e := ((((Fast.num 4).mul t).power hd sd).mul ((Fast.num 8).mul t))
  have f := (hm.power hd sd).mul ((Fast.num 2).power hm sm)
  exact f.mul (((t.mul e).power hq sq).mul (((Fast.num 2).power fa sa).mul (t.power hm sm)))

def tw (N B : ℕ) := 8*((B+2)*(2*N+1)+1)
lemma Fast.tw' (h : Fast Γ N) (v : Fast Γ B) : Fast Γ (fun x => tw (N x) (B x)) :=
  (Fast.num 8).mul (((v.add (.num 2)).mul (((Fast.num 2).mul h).add (.num 1))).add (.num 1))
lemma Small.tw' (h : Small Γ N) (v : Small Γ B) : Small Γ (fun x => tw (N x) (B x)) :=
  (Small.num 8).mul (((v.add (.num 2)).mul (((Small.num 2).mul h).add (.num 1))).add (.num 1))

#print axioms ampLaw
#print axioms rawLaw
#print axioms Fast.raw
end
end PriceTime
