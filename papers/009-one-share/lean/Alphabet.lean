import Strict
namespace Astra.Share
noncomputable section
open Classical Finset CNF
variable {L n c : ℕ}

lemma places_inj (hc : need L c ≤ L) : Function.Injective (places hc) := by
  intro i j
  cases i <;> cases j <;> simp [places,pins,Fin.ext_iff] <;> omega

lemma apart (hn : n ≤ 4*L) (hc : need L c ≤ L) (i : Fix (need L c)) (j : Fin n) :
    active hn j ≠ places hc i := by
  cases i <;> simp [places,pins,active,assignment,Fin.ext_iff] <;> omega

theorem alphabet (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (j : Fin n)
    (i : Fin (5*L+1)) :
    direction F hn hc (axis j 1) i ∈ ({-2,0,1,2} : Finset ℝ) := by
  have t : (∑ k, |axis j 1 k|) = 1 := by simp [axis,abs_ite]
  have e : extend (active hn) (axis j 1) i = if active hn j = i then 1 else 0 := by
    unfold extend
    rw [sum_eq_single j]
    · simp [axis]
    · intro k _ h
      simp [axis,Ne.symm h]
    · simp
  simp only [direction,t,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e]
  by_cases inside : ∃ k, places hc k = i
  · obtain ⟨k,rfl⟩ := inside
    rw [if_neg (apart hn hc k j)]
    have p : priority F hn hc (places hc k) = favor (word (pattern F hn hc)) k := by
      simp [priority,extend,(places_inj hc).eq_iff]
    rw [p]
    unfold favor
    split <;> norm_num
  · push_neg at inside
    have p : priority F hn hc i = 0 := by simp [priority,extend,inside]
    rw [p]
    split <;> norm_num

theorem price_sat (F : Formula n c) (hn : slots n c ≤ 4*L) (hc : need L (c+c) ≤ L)
    {μ : ℝ} (pμ : 1 < μ) (room : μ ≤ 2^((L-need L (c+c))+(4*L-slots n c)))
    {A f a} (p : Program _ A) (ho : (f,a) ∈ A)
    (ok : Works (flagged L) μ f) :
    let w := axis (bit n c) 1
    a (direction (guard F) hn hc w) = baseline (guard F) hn hc w +
      if ∃ y, Satisfies F y then 1 else 0 := by
  obtain ⟨h,hs⟩ := optimum_exists (Study.flagged_inhabited L)
  exact decide_sat F hn hc pμ room hs p ho ((works_iff (binary_flagged L) hs).mp ok)

end
end Astra.Share
