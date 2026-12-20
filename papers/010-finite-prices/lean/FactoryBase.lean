import RandomChecks
import Reindex16
import WideLimits
import FlagBank
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {m q h l d e z j y t k R b a g ell u w r : ℕ}

structure Factory (m q h l d e z j y t k R b a g ell u w r : ℕ) : Prop where
  kp : 0 < k
  ap : 0 < a
  ratio : k ≤ R
  ample : 1024*2^j ≤ d
  rare : 2^160*R ≤ 16^(2^j)
  length : m ≤ 2^140*z
  hit : 4*z ≤ y*R
  entropy : 7*(2^l*(R*R)) + r ≤ z
  spread : q ≤ 2*2^l
  yp : 0 < y
  bases : y*R < h
  slots : 2^l + m*d/t ≤ q
  pad : q*t ≤ e*m
  scale : 17 ≤ t
  kt : k ≤ t
  kb : 4*t ≤ b*k
  ba : b*a ≤ t
  gp : 0 < g
  few : 128*(2*g) ≤ b*a
  support : 128*u ≤ b*a*k
  budget : 2^r*q ≤ t^(29*(2*k*(b*a)))
  wide : t*(2*k)*(2*t^100)^4 < 2^w
  gap : 64*(q * (k*(u+1)) + R*((e+d)*(5*(m*(2*ell))))) < q * R * (u+1)

abbrev Plans (m q t d l : ℕ) := Moment.Prefix m d l → Routes (Fin m) q t

def Valid (e : ℕ) (p : Plans m q t d l) := ∀ x, Moment.Fits (e:=e) (Moment.marks x) (p x)

variable (s : Factory m q h l d e z j y t k R b a g ell u w r)
include s in
lemma Factory.parts : (∃ p : Plans m q t d l, Valid e p) ∧ (∃ c f : Astra.Line k t b, Lines c f) :=
  ⟨Moment.public_bank (by have := s.scale; omega) s.slots s.pad,
    lines_exist s.scale s.kp s.kt s.ba s.ap⟩

lemma rate_of_card {X : Type} [Fintype X] (bad : X → Prop) [db : DecidablePred bad]
    (hc : 2^r*(univ.filter bad).card ≤ Fintype.card X) :
    Rate bad (1 / 2^r) := by
  rw [Rate,ntrue_card,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  rw [Subsingleton.elim db (fun i => Classical.propDecidable (bad i))] at hc
  exact_mod_cast hc

variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq J]
variable {p : Plans m q t d l} {c f : Astra.Line k t b}
abbrev Header (m d l t : ℕ) (J : Type) := Moment.Prefix m d l × (J → Fin (t^100))
variable (G : Groups (Fin m) Q) (cap : ∀ i, (G i).card ≤ 16384)

def Factory.panel (p : Plans m q t d l) (c f : Astra.Line k t b)
    (tap : Fin q → Addresses k b a → J) (v : Header m d l t J) :=
  joined G cap (p v.1) (byTap c f tap v.2) s.wide

end
end Astra.Finite
