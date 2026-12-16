import Partition
import Mask

/-! Uniform bounds for the state and announcement counts in Study 002.
All exponents are chosen before the input, the budget and the circuit.
The final estimate keeps the dependence on the source size linear.
-/
namespace Hazard.Packing
noncomputable section
open Fast

def width (n : ℕ) := len (len n)

theorem enough (n : ℕ) : n ≤ 2^(2^(width n)) := by
  have large (j : ℕ) : j ≤ 2^len j :=
    le_trans (Nat.le_succ j) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j+1)).le
  exact (large n).trans (Nat.pow_le_pow_right (by decide) (large (len n)))

structure Input where
  n : ℕ
  k : ℕ
  s : ℕ
  pos : 0 < k
  le : k ≤ n

def Input.base (x : Input) := 2^x.k * (x.n+1)

theorem base_pow (x : Input) : 2^x.k ≤ x.base :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
theorem base_n (x : Input) : x.n+1 ≤ x.base :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
theorem base_two (x : Input) : 2 ≤ x.base :=
  le_trans (show 2 ≤ x.n+1 from Nat.succ_le_succ (x.pos.trans_le x.le)) (base_n x)

def Bound (r f : Input → ℕ) := ∃ c : ℕ, ∀ x, f x ≤ x.base^c * r x
abbrev Small := Bound (fun _ => 1)
abbrev Linear := Bound (fun x => x.s+1)

variable {r f g : Input → ℕ}

theorem Bound.add (p : Bound r f) (q : Bound r g) : Bound r (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  refine ⟨a+b+1,fun x => ?_⟩
  have pos : 0 < x.base := lt_of_lt_of_le (by decide) (base_two x)
  have aux (i : ℕ) (le : i ≤ a+b) :
      x.base^i * r x ≤ x.base^(a+b) * r x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos le)
  apply (Nat.add_le_add ((ha x).trans (aux _ (by omega)))
    ((hb x).trans (aux _ (by omega)))).trans
  rw [← two_mul, pow_succ',mul_assoc]
  exact Nat.mul_le_mul_right _ (base_two x)

theorem Bound.times (p : Small f) (q : Bound r g) : Bound r (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  refine ⟨a+b, fun x => ?_⟩
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul (by simpa using ha x) (hb x)

theorem Bound.power (p : Small f) (d : ℕ) : Small (fun x => f x ^ d) := by
  obtain ⟨a,ha⟩ := p
  refine ⟨a*d, fun x => ?_⟩
  rw [mul_one,pow_mul]
  exact Nat.pow_le_pow_left (by simpa using ha x) d

theorem Bound.linear (p : Small f) : Linear f := by
  obtain ⟨a,h⟩ := p
  exact ⟨a,fun x => (h x).trans (Nat.mul_le_mul_left _ (Nat.succ_pos _))⟩

theorem number (c : ℕ) : Small (fun _ => c) :=
  ⟨c,fun x => by
    rw [mul_one]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (base_two x) _)⟩

theorem smallN : Small Input.n :=
  ⟨1,fun x => by simpa using (Nat.le_succ _).trans (base_n x)⟩

theorem smallK : Small Input.k :=
  ⟨1,fun x => by simpa using x.le.trans ((Nat.le_succ _).trans (base_n x))⟩

theorem twoK : Small (fun x => 2^x.k) :=
  ⟨1,fun x => by simpa using base_pow x⟩

theorem twoLen : Small (fun x => 2^len x.n) := by
  refine ⟨2,fun x => ?_⟩
  change 2^len x.n ≤ x.base^2 * 1
  rw [mul_one,len,pow_succ,sq]
  exact Nat.mul_le_mul ((Nat.pow_log_le_self _ (Nat.succ_ne_zero _)).trans (base_n x)) (base_two x)

theorem Bound.exch (p : Small f) (q : Bound r g) (one : Bound r (fun _ => 1)) :
    Bound r (fun x => exchange (f x) (g x)) :=
  (p.times (((p.times (q.add one)).add one).add one)).add one

theorem dominated (p : Small f) (h : ∀ x, g x ≤ f x) : Small g := by
  obtain ⟨a,ha⟩ := p
  exact ⟨a,fun x => (h x).trans (ha x)⟩

theorem poly_width (d : ℕ) : Small (fun x => 2^((width x.n + 1)^d)) := by
  let c := (2^d * (d.factorial * 2^(1+d))) * 2
  apply dominated (twoLen.power c)
  intro x
  dsimp only
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have w : 0 < width x.n := Nat.succ_pos _
  have l : 0 < len x.n := Nat.succ_pos _
  calc
    _ ≤ (2 * width x.n)^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^d * ((d.factorial * 2^(1+d)) * (2*len x.n)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ ((len_power _ d).trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by unfold c; ring

theorem message_size : Small (fun x => msgSlots (width x.n)) := by
  apply dominated ((poly_width 11).power 1026)
  intro x
  dsimp only [msgSlots]
  rw [← pow_mul,mul_comm 1026]

def blockLimit (k b : ℕ) := k/b+1+k/b

theorem state_size : Small (fun x =>
    (2^(37*(width x.n+1)))^(blockLimit x.k (width x.n))) := by
  apply dominated ((twoK.power 148).times ((poly_width 1).power 37))
  intro x
  dsimp only [blockLimit]
  rw [pow_one,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  let b := width x.n
  have hb : 0 < b := Nat.succ_pos _
  have h : (b+1)*(x.k/b) ≤ 2*x.k := by
    have := Nat.mul_div_le x.k b
    have := Nat.div_le_self x.k b
    rw [add_mul,one_mul]
    omega
  change 37*(b+1)*(x.k/b+1+x.k/b) ≤ x.k*148+(b+1)*37
  rw [mul_assoc, mul_add (b+1), mul_add (b+1), mul_one,mul_add 37,mul_add 37]
  omega

theorem hash_size : Small (fun x => hashLimit x.n x.k) := by
  have p := ((number 2).times ((smallK.power 2).times ((number 2).times smallN))).power 2
  apply dominated ((p.times ((number 4).times (smallK.power 2))).times (twoK.power 36))
  intro x
  dsimp only [hashLimit]
  rw [← pow_mul _ x.k,mul_comm 36 x.k]

theorem profile_size : Small (fun x => 2^(x.k+(x.k/width x.n+1))) := by
  apply dominated ((twoK.power 3))
  intro x
  dsimp only
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.div_le_self x.k (width x.n)
  have := x.pos
  omega

def total (n k s : ℕ) :=
  let b := width n
  exchange (hashLimit n k)
    (partitionCost k b (fixedCost k b n (blockLimit k b) s))

theorem total_linear : Linear (fun x => total x.n x.k x.s) := by
  have one := number 1
  have oneL := one.linear
  have choice := message_size.exch (message_size.exch one one) one
  have widthSize := (((number 10).times smallN).add (number 4)).add choice
  have origin : Linear Input.s := ⟨0,fun x => by simp⟩
  have lit : Linear (fun x => x.s * (10*x.n+4+switchCost (width x.n))) := by
    simp only [mul_comm (Input.s _)]
    exact widthSize.times origin
  have powK (d : ℕ) : Small (fun x => 2^(d*x.k)) := by
    apply dominated (twoK.power d)
    intro x
    dsimp only
    rw [← pow_mul,mul_comm d]
  have visit := (powK 2).exch lit oneL
  have wrap := (((number 2).times smallK).add one).times
    (state_size.times ((smallK.add one).power 2))
  have fixed := wrap.times visit
  have refinements := (powK 48).times (fixed.add oneL)
  have grouped := (profile_size.times ((refinements.add oneL).add oneL)).add oneL
  exact hash_size.exch grouped oneL

theorem total_bound :
    ∃ c : ℕ, ∀ n k s : ℕ, 0 < k → k ≤ n →
      total n k s ≤ 2^(c*k) * (n+1)^c * (s+1) := by
  obtain ⟨c,h⟩ := total_linear
  refine ⟨c,fun n k s hp hl => ?_⟩
  have hh := h ⟨n,k,s,hp,hl⟩
  dsimp only [Input.base] at hh
  rwa [mul_pow,← pow_mul,mul_comm k c] at hh

#print axioms total_bound

end
end Hazard.Packing
