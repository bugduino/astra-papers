import Certificates
namespace Astra.Cert
noncomputable section
open Classical Finset
variable {X : Type} {P : Pred X} {a b c : Wire X} {n m w : ℕ}

lemma Proves.gate (pa : Proves P (Knows a) n) (pb : Proves P (Knows b) m)
    (f : Bool → Bool → Bool) : Proves P (Knows (fun x => f (a x) (b x))) (n+m+4) :=
  (pa.join pb).next (binary a b f)

def Three (a b c : Wire X) := Both (Knows a) (Both (Knows b) (Knows c))

lemma triple (a b c : Wire X) (f : Bool → Bool → Bool → Bool) :
    Proves (Three a b c) (Knows (fun x => f (a x) (b x) (c x))) 20 := by
  let P := Three a b c
  have ha : Proves P (Knows a) 0 := trivial_step (fun _ _ h => h.1)
  have hb : Proves P (Knows b) 0 := trivial_step (fun _ _ h => h.2.1)
  have hc : Proves P (Knows c) 0 := trivial_step (fun _ _ h => h.2.2)
  have h1 := ha.gate (hb.gate hc (f true)) (fun x y => x && y)
  have h0 := ha.gate (hb.gate hc (f false)) (fun x y => (!x) && y)
  have h := h1.gate h0 (fun x y => x || y)
  have he : (fun x => (a x && f true (b x) (c x)) || ((!a x) && f false (b x) (c x))) =
      fun x => f (a x) (b x) (c x) := by
    funext x
    cases a x <;> simp
  rw [← he]
  exact h

def oddBit (a : ℤ) := decide (a%2 = 1)
def valBit (u : Bool) : ℤ := if u then 1 else 0
def digitAt : ℕ → ℤ → Bool
  | 0, z => oddBit z
  | i+1, z => digitAt i (z/2)
def Known (w : ℕ) (f : X → ℤ) : Pred X :=
  fun x e => ∀ i < w, Knows (fun x => digitAt i (f x)) x e

lemma bottom (f : X → ℤ) :
    Proves P (Known 0 f) 0 := trivial_step fun _ _ _ i hi => by omega

lemma digit_const (w : ℕ) (z : ℤ) :
    Proves P (Known w (fun _ : X => z)) w := by
  have h := parallel (P:=P) (fun i : Fin w => Knows (fun _ => digitAt i.val z))
    (fun i => (constant X _).pre (fun _ _ _ => trivial))
  exact (h.post (R:=Known w (fun _ => z)) (fun _ _ _ he i hi => he ⟨i,hi⟩)).weaken (by simp)

lemma Known.hi {x : X} {e : State X} {f : X → ℤ} (h : Known (w+1) f x e) :
    Known w (fun y => f y / 2) x e :=
  fun i hi => h (i+1) (by omega)

lemma remBit (z : ℤ) : valBit (oddBit z) = z % 2 := by
  simp [valBit,oddBit]
  split <;> omega

def lowSum (a b c : Bool) := oddBit (valBit a + valBit b + valBit c)
def carry (a b c : Bool) := decide (2 ≤ valBit a + valBit b + valBit c)

lemma carry_split (a b : ℤ) (c : Bool) :
    oddBit (a+b+valBit c) = lowSum (oddBit a) (oddBit b) c ∧
    (a+b+valBit c)/2 = a/2 + b/2 + valBit (carry (oddBit a) (oddBit b) c) := by
  simp only [lowSum,carry,remBit]
  simp [oddBit,valBit]
  cases c <;> simp <;> split <;> omega

theorem adc (w : ℕ) (a b : X → ℤ) (c : Wire X) :
    Proves (Both (Known w a) (Both (Known w b) (Knows c)))
      (Known w (fun x => a x + b x + valBit (c x))) (40*w) := by
  induction w generalizing a b c with
  | zero => exact bottom _
  | succ w ih =>
    let α := fun x => oddBit (a x)
    let β := fun x => oddBit (b x)
    let γ := fun x => carry (α x) (β x) (c x)
    let u := fun x => lowSum (α x) (β x) (c x)
    let P := Both (Known (w+1) a) (Both (Known (w+1) b) (Knows c))
    have step : Proves P (Both (Knows u) (Knows γ)) 40 :=
      ((triple α β c lowSum).join (triple α β c carry)).pre
        (fun _ _ h => ⟨h.1 0 (by omega),h.2.1 0 (by omega),h.2.2⟩)
    let f := fun x => a x + b x + valBit (c x)
    have h0 : (fun x => digitAt 0 (f x)) = u :=
      funext (fun x => (carry_split _ _ _).1)
    have h1 : (fun x => f x / 2) = fun x => a x / 2 + b x / 2 + valBit (γ x) :=
      funext (fun x => (carry_split _ _ _).2)
    have hi := (ih (fun x => a x / 2) (fun x => b x / 2) γ).pre
      (R:=Both P (Both (Knows u) (Knows γ))) (fun _ _ h => ⟨Known.hi h.1.1,
        Known.hi h.1.2.1,h.2.2⟩)
    rw [← h1] at hi
    refine (step.keep.next (hi.post (R:=Known (w+1) f) ?_)).weaken (by omega)
    intro x e h h' i hi
    cases i with
    | zero => rw [h0]; exact h.2.1
    | succ i => exact h' i (by omega)

theorem plus (w : ℕ) (a b : X → ℤ) : Proves (Both (Known w a) (Known w b))
    (Known w (fun x => a x + b x)) (1+40*w) := by
  let P := Both (Known w a) (Known w b)
  have h : Proves P (Knows (fun _ => false)) 1 := (constant X false).pre fun _ _ _ => trivial
  have hh := h.keep.next ((adc w a b (fun _ => false)).pre
    (fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩))
  simpa [valBit] using hh

#print axioms plus
end
end Astra.Cert
