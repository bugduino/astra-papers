import Trials
import Realized

namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I D C : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype D]
    {l : Tape (Option J) (V J)} {T d k ell g R h n : ℕ}

abbrev BaseDraw (D : Type) (T d : ℕ) := D → Fin (T * U T d 0)
abbrev Sample (I D : Type) (T d : ℕ) :=
  Play I d × BaseDraw D T d × Amps T d × (I → Fin T)

structure Scheme (I J D C : Type) where
  ix : I → J
  inj : Function.Injective ix
  report : (I → Bool) → C
  H : D → V I
  integral : ∀ i, Integral (H i)
  pin : C → V J

variable (L : Scheme I J D C)

def center (b : BaseDraw D T d) (c : C) :=
  draw (L.pin c) (reportRows L.ix L.H) b

def point (z : Sample I D T d) :=
  query L.ix (center L z.2.1) z.2.2.1 z.1.1 z.1.2 (L.report z.1.2) z.2.2.2

def BadRoot (l : Tape (Option J) (V J)) (z : Sample I D T d) :=
  ¬Clean l (reportRows L.ix L.H) (U T d 0) (center L z.2.1 (L.report z.1.2))
def BadStep (l : Tape (Option J) (V J)) (z : Sample I D T d) :=
  disrupted l L.ix (center L z.2.1) z.1.1 z.1.2 (L.report z.1.2) z.2.2.1

theorem first_error (sm : ∀ t ∈ l, Small k t.z) (reg : ∀ t ∈ l, Regular n t.z)
    (len : l.length ≤ 2^k) (hp : 0 < T) (d : ℕ) :
    Rate (BadRoot (T:=T) (d:=d) L l) (loss n k T) := by
  refine by_left (fun play => by_right (fun rest => ?_))
  apply Rate.grow _ (loss_scale n k hp (upos hp d 0))
  exact clean_count sm reg len (L.pin (L.report play.2)) _
    (report_integral L.ix L.integral) (Nat.mul_pos hp (upos hp d 0)) (Nat.cast_nonneg _)

theorem step_error (sm : ∀ t ∈ l, Small k t.z) (reg : ∀ t ∈ l, Regular n t.z)
    (len : l.length ≤ 2^k) (hp : 0 < T) (d : ℕ) :
    Rate (BadStep (T:=T) (d:=d) L l) (d*loss n k T) := by
  refine by_left (fun play => by_left (fun b => by_right (fun w => ?_)))
  exact later sm reg len hp L.ix (center L b) play.1 play.2 (L.report play.2)

def Exposes (F : Finset (V J)) (opt : Fn J) (T d : ℕ) :=
  ∀ (a : Fin d → I) (y : I → Bool) (b : BaseDraw D T d) (e : Amps T d),
    ∃ v ∈ F, v ∘ L.ix = word y ∧
      ∀ w, opt (point L ((a,y),b,e,w)) = form v (point L ((a,y),b,e,w))

def Answer (f : Family J) (z : Sample I D T d) :=
  part L.ix f (point L z) = word z.1.2

theorem final_error {F : Finset (V J)} {r : Fn J} {a : Family J}
    (hb : Binary F) {opt : Fn J} (hs : Supports F opt) (ex : Exposes L F opt T d)
    (cover : Small k a) (tr : Tracks n r a)
    (hp : 0 < T) {K E : ℝ} (hk : 1 ≤ K) (ep : 0 ≤ E) (err : 2^n+lg K+lg F.card ≤ E) :
    Rate (fun z : Sample I D T d => Success F r K (point L z) ∧ ¬Answer L a z)
      (2^k * ((2*E+1)/T)) := by
  refine by_left (fun play => by_left (fun b => by_left (fun e => ?_)))
  obtain ⟨v,hv,eq,top⟩ := ex play.1 play.2 b e
  let base := tipped L.ix T (before L.ix (center L b) e play.1
    (play.2 ∘ play.1) (L.report play.2) d) play.2
  have wrong := false_match hb hv hs cover tr base _ (unit_integral L.ix) hp hk ep err
  unfold Rate
  refine le_trans ?_ (wrong.trans (le_of_eq (by ring)))
  apply ntrue_le
  rintro ω ⟨good,miss⟩
  refine ⟨good,top ω,?_⟩
  by_contra e
  exact miss ((unit_exact e).trans eq)

end
end Astra.Finite
