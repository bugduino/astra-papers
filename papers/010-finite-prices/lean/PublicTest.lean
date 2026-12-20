import Tagged
import IntegerPrices
import Lengths
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {X I P J D U : Type} [Fintype X] [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] {H r d B ell h g R n k p : ℕ}

def Eligible (f : Fn J) (B additions depth : ℕ) :=
  (∃ n k A, Shared J n k A ∧ f ∈ A ∧ n ≤ B ∧ k ≤ additions) ∨
  (∃ n l, Rational J n l f ∧ (n ≤ 10*depth ∨ l ≤ 2^depth))

structure Limits (m c h ell R g d r p : ℕ) : Prop where
  size : h ≤ m
  block : 0 < g
  price : 0 < ell
  cost : ell * R ≤ g
  main : r ≤ p
  depth : 10*p ≤ m
  tail : 2*m*(p + 3*(10*p)) ≤ d*h
  space : c+d+g+p ≤ m

lemma Limits.parameters {m c : ℕ} (a : Limits m c h ell R g d r p)
    (len : m ≤ B) (small : k ≤ ell*p) :
    Parameters m (2^c) h ell R g d r B k := by
  have hh := a.space
  have hm := a.main
  refine ⟨a.size,a.block,a.price,a.cost,by omega,by omega,?_,c,le_rfl,by omega⟩
  have hk : k/ell ≤ p := Nat.div_le_of_le_mul small
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) a.tail

lemma expanded (J : Type) [Fintype J] (B : ℕ) : B ≤ depthCap J B :=
  le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right (B+2) (by omega))

variable [Nonempty I] {F : Finset (V J)}
lemma Test.eligible {C : Type} [Fintype C] {L : Scheme I J D C} (t : Test L F (depthCap J B) d h)
    (rob : Robust (nullspace L.H) g ell R h)
    (par : Limits (Fintype.card I) (Fintype.card P) h ell R g d r p)
    (cc : Fintype.card C = 2^Fintype.card P)
    (len : Fintype.card J ≤ B)
    {K : ℝ} (hk : 1 ≤ K) (hK : K ≤ tolerance B)
    {f : Fn J} (small : Eligible f B (ell*p) p) :
    Rate (fun z : Sample I D (grid (depthCap J B)) d => Success F f K (point L z)) (4/2^r) := by
  have sz := Fintype.card_le_of_injective L.ix L.inj
  have cap := expanded J B
  have kk := hK.trans (show tolerance B ≤ tolerance (depthCap J B) from
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) cap))
  have hr := par.main
  have hd := par.depth
  rcases small with ⟨n,k,A,c,o,hn,ha⟩|⟨n,l,c,e⟩
  · have pm := par.parameters (sz.trans (len.trans cap)) ha
    rw [←cc] at pm
    exact t.shared rob pm hk kk (hn.trans cap) (len.trans cap) c o
  · have hi := par.space
    exact t.shallow (by omega) (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (hd.trans (sz.trans len)) _)) ((Nat.mul_le_mul_left _ (by omega)).trans par.tail)
      cc.le (by omega) hk kk c e

abbrev Draws (X I J D : Type) [Fintype J] (B d : ℕ) :=
  X × Sample I D (grid (depthCap J B)) d

variable (A : X → Data I P D H) (ports : ∀ x, FiberMap I J U (P → Bool) F (A x).report)
def runPrice (B d : ℕ) (u : Draws X I J D B d) :=
  point ((A u.1).place (ports u.1) (depthCap J B) d) u.2

structure Guarantee (F : Finset (V J)) (price : X → V J) (B d r additions dep : ℕ) : Prop where
  live : Nonempty X
  integer : ∀ x, Integral (price x)
  bounded : ∀ x i, |price x i| ≤ (2:ℝ)^digits (Fintype.card J) d (depthCap J B)
  rare : ∀ K, 1 ≤ K → K ≤ tolerance B → ∀ f, Eligible f B additions dep →
    Rate (fun x => Success F f K (price x)) (6/2^r)

lemma Guarantee.reindex {price : X → V J} {a b : Fintype X}
    (v : @Guarantee X J a _ F price B d r k p) :
    @Guarantee X J b _ F price B d r k p := by
  have he := Subsingleton.elim a b
  subst a
  exact v

theorem public_test [Nonempty X] (hb : Binary F)
    (par : Limits (Fintype.card I) (Fintype.card P) h ell R g d r p)
    (fail : Rate (fun x => let W := nullspace (A x).rows
      ¬(Apart W h ∧ Robust W g ell R h)) (2/2^r))
    (rows : Fintype.card D ≤ 2*Fintype.card J) (bound : H ≤ (2^Fintype.card J)^402)
    (len : Fintype.card J ≤ B) :
    Guarantee F (runPrice A ports B d) B d r (ell*p) p := by
  have sz := fun x => Fintype.card_le_of_injective (ports x).ix (ports x).inj
  have cap := expanded J B
  refine ⟨⟨Classical.arbitrary X,Classical.choice (seeds I D _ _)⟩,?_,?_,?_⟩
  · exact fun x => ((A x.1).place (ports x.1) _ _).integral_point
      (Integral.lock (ports x.1).q (ports x.1).bits _) x.2
  · intro x i
    have hh := ((A x.1).place (ports x.1) (depthCap J B) d).size_point (A x.1).bound
      (grid_pos _) (ports x.1).pins (bits:=(ports x.1).bits) rfl x.2 i
    exact hh.trans (by exact_mod_cast width_bound J D (d:=d) (B:=depthCap J B) rows bound)
  intro K hk hK f small
  refine average fail ?_
  intro x hx
  have st : d ≤ depthCap J B := by have := par.space; have := sz x; omega
  have t := (A x).transfer (ports x) hb hx.1 par.size st
  have result := t.eligible hx.2 par report_size len hk hK small
  exact result.reindex

#print axioms public_test
end
end Astra.Finite
