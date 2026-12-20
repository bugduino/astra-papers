import Scales10
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I J D C : Type} [Fintype I] [Fintype J] {T d : ℕ}

def unitRows (ix : I → J) (i : I) := axis (ix i) 1
def tipped (ix : I → J) (T : ℕ) (p : V J) (y : I → Bool) :=
  p + extend ix (fun i => 4*T*sign (y i))
def query (ix : I → J) (center : C → V J) (e : Amps T d)
    (a : Fin d → I) (y : I → Bool) (c : C) (w : I → Fin T) :=
  draw (tipped ix T (before ix center e a (y ∘ a) c d) y) (unitRows ix) w

lemma unit_integral (ix : I → J) : ∀ i, Integral (unitRows ix i) := by
  intro i j
  unfold unitRows axis
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

lemma report_integral (ix : I → J) {H : D → V I} (int : ∀ i, Integral (H i)) :
    ∀ j, Integral (reportRows ix H j) := by
  intro j u
  choose z hz using int j
  exact ⟨∑ i, if ix i = u then z i else 0, by simp [reportRows,extend,hz]⟩

lemma direction_integral (ix : I → J) (i : I) (b : Bool) :
    ∀ j, Integral (direction ix i (sign b) j) := by
  intro j u
  by_cases h : ix i = u
  · cases b
    · exact ⟨-1,by simp [direction,axis,sign,h]⟩
    · exact ⟨1,by simp [direction,axis,sign,h]⟩
  · exact ⟨0,by simp [direction,axis,h]⟩

lemma spread_eq (ix : I → J) (p : V J) (y : I → Bool) (w : I → Fin T) :
    draw (tipped ix T p y) (unitRows ix) w =
       p + extend ix (fun i => 4*T*sign (y i)+(w i).val) := by
  ext j
  simp only [draw,tipped,Pi.add_apply,extend,unitRows,axis,mul_ite,mul_one,mul_zero,
    add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma box_last (ix : I → J) (hi : Function.Injective ix)
    (p : V J) (y : I → Bool) (w : I → Fin T) (d : ℕ) :
    Within (draw (tipped ix T p y) (unitRows ix) w) p (U T d d) := by
  rw [spread_eq]
  intro j
  simp only [U,Nat.sub_self,pow_zero,one_mul,Nat.cast_mul,Nat.cast_ofNat,
    Pi.add_apply,add_sub_cancel_left]
  by_cases mem : ∃ i, ix i = j
  · obtain ⟨i,rfl⟩ := mem
    have le : ((w i).val:ℝ) ≤ T := by exact_mod_cast (w i).isLt.le
    simp [extend,hi.eq_iff]
    unfold sign
    split <;> simp only [mul_neg,mul_one] <;> rw [abs_le] <;>
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (w i).val]
  · push_neg at mem
    simp [extend,mem]

lemma boxes (hp : 0 < T) (ix : I → J) (hi : Function.Injective ix)
    (center : C → V J) (e : Amps T d)
    (a : Fin d → I) (y : I → Bool) (c : C) (w : I → Fin T) :
    Within (query ix center e a y c w) (center c) (U T d 0) ∧
    ∀ j, Within (query ix center e a y c w)
      (testAt ix center e a (y ∘ a) c j) (scale T j) := by
  have b := nested hp ix center e a (y ∘ a) c (query ix center e a y c w)
    (box_last ix hi _ y w d)
  exact ⟨by simpa [before] using b 0 (Nat.zero_le _),fun j => b _ j.isLt⟩

lemma unit_exact {ix : I → J} {a : Line J} {v : V J} (h : ¬moves (unitRows ix) a (liftWord v)) :
    grad a ∘ ix = v ∘ ix := by
  funext i
  have eq : form (grad a-grad (liftWord v)) (unitRows ix i) = 0 := by_contra fun e => h ⟨i,e⟩
  simpa [form,unitRows,axis,mul_ite,sub_eq_zero] using eq

end
end Astra.Finite
