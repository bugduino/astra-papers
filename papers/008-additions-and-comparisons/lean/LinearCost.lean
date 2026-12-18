import Adder
namespace Astra.Cert
noncomputable section
open Classical Finset
variable {X J : Type} {P Q : Pred X} {w n : ℕ}

lemma low_equal {u v : ℤ} (k : ℤ) (h : u = v + 2^w*k) :
    ∀ i < w, digitAt i u = digitAt i v := by
  induction w generalizing u v with
  | zero => intro i hi; omega
  | succ w ih =>
    rw [pow_succ, mul_assoc, mul_comm (2:ℤ) k,← mul_assoc] at h
    intro i hi
    cases i with
    | zero =>
      simp only [digitAt,oddBit]
      rw [show u % 2 = v % 2 by omega]
    | succ i =>
      exact ih (u:=u/2) (v:=v/2) (by omega) i (by omega)

lemma low_inj {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u < 2^w) (hv' : v < 2^w)
    (h : ∀ i < w, digitAt i u = digitAt i v) : u = v := by
  induction w generalizing u v with
  | zero => simp at hu' hv'; omega
  | succ w ih =>
    rw [pow_succ] at hu' hv'
    have h1 := ih (u:=u/2) (v:=v/2) (by omega) (by omega) (by omega) (by omega)
      (fun i hi => h (i+1) (by omega))
    have h2 := congrArg valBit (h 0 (by omega))
    simp only [digitAt,remBit] at h2
    omega

lemma scale_small (a : X → ℤ) (w d : ℕ) {z : ℤ} (hz : 0 ≤ z) (hu : z < 2^d) :
    Proves (Known w a) (Known w (fun x => z*a x)) (w + d*(2*(1+40*w))) := by
  induction d generalizing z with
  | zero =>
    simp at hu
    have : z = 0 := by omega
    simpa [this] using digit_const (P:=Known w a) w 0
  | succ d ih =>
    rw [pow_succ] at hu
    have h := ih (z:=z/2) (by omega) (by omega)
    let b := fun x => z/2*a x
    have hd := (plus w b b).pre (R:=Known w b) (fun _ _ h => ⟨h,h⟩)
    have h2 := (h.next hd).keep
    by_cases hz' : z % 2 = 0
    · have he : (fun x => z*a x) = fun x => b x + b x := by
        funext x
        unfold b
        conv_lhs => rw [show z = z/2 + z/2 by omega,add_mul]
      rw [he]
      exact (h.next hd).weaken (by nlinarith)
    · have he : (fun x => z*a x) = fun x => b x + b x + a x := by
        funext x
        unfold b
        conv_lhs => rw [show z = z/2 + z/2 + 1 by omega,add_mul,add_mul,one_mul]
      rw [he]
      exact (h2.next ((plus w (fun x => b x + b x) a).pre
        (fun _ _ h => ⟨h.2,h.1⟩))).weaken (by nlinarith)

def work (w : ℕ) := (w+w*(2*(1+40*w))) + (1+40*w)

theorem scale (a : X → ℤ) (w : ℕ) (z : ℤ) :
    Proves (Known w a) (Known w (fun x => z*a x)) (w+w*(2*(1+40*w))) := by
  have hp : (0:ℤ) < 2^w := by positivity
  have h := scale_small a w w (Int.emod_nonneg z hp.ne') (Int.emod_lt_of_pos z hp)
  refine h.post ?_
  intro x e _ h i hi
  have he : (fun y => digitAt i (z*a y)) =
      (fun y => digitAt i (z % 2^w * a y)) := by
    funext y
    apply low_equal (w:=w) ((z/2^w)*a y) _ i hi
    calc
      _ = (z % 2^w + 2^w*(z/2^w))*a y := by rw [Int.emod_add_ediv]
      _ = _ := by ring
  rw [he]
  exact h i hi

theorem weighted (S : Finset J) (a : J → X → ℤ) (z : J → ℤ)
    (ha : ∀ x e, P x e → ∀ j ∈ S, Known w (a j) x e) :
    Proves P (Known w (fun x => ∑ j ∈ S, z j * a j x)) (w + S.card*work w) := by
  induction S using Finset.induction_on with
  | empty => simpa using digit_const (P:=P) w 0
  | @insert j S hj ih =>
    have hh := ih (fun x e h i hi => ha x e h _ (mem_insert_of_mem hi))
    have hs := (scale (a j) w (z j)).pre (R:=P) (fun x e h => ha x e h _ (mem_insert_self _ _))
    simp only [sum_insert hj,card_insert_of_not_mem hj]
    exact ((hs.join hh).next (plus _ _ _)).weaken (by unfold work; exact le_of_eq (by ring))

theorem dot [Fintype J] (a : J → X → ℤ) (z : J → ℤ)
    (ha : ∀ x e, P x e → ∀ j, Known w (a j) x e) :
    Proves P (Known w (fun x => ∑ j, z j * a j x)) (w + Fintype.card J*work w) := by
  simpa only [card_univ] using weighted univ a z (w:=w) (P:=P) (fun x e h j _ => ha x e h j)

#print axioms dot
#print axioms low_inj
end
end Astra.Cert
