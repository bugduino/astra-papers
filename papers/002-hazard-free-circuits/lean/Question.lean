import Gates

namespace Hazard
noncomputable section
open Classical Finset
variable {I : Type} [Fintype I]

/-- Every finite truth table is implementable, including the empty-input case. -/
theorem realizable (f : (I → Bool) → Bool) :
    ∃ c : Circuit I, c.eval = f := by
  have eqWord (x : I → Bool) (s : Finset I) :
      ∃ c : Circuit I, ∀ y, c.eval y = true ↔ ∀ i ∈ s, y i = x i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.con true, by simp [Circuit.eval]⟩
    | @insert i s _ ih =>
      obtain ⟨c,hc⟩ := ih
      let g : Circuit I := if x i then .inp i else .neg (.inp i)
      refine ⟨.gate false g c, fun y => ?_⟩
      cases hi : x i <;> simp [g, Circuit.eval, pair, hi, hc]
  have disj (s : Finset (I → Bool)) :
      ∃ c : Circuit I, ∀ y, c.eval y = true ↔ y ∈ s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.con false, by simp [Circuit.eval]⟩
    | @insert x s _ ih =>
      obtain ⟨p,hp⟩ := eqWord x univ
      obtain ⟨c,hc⟩ := ih
      refine ⟨.gate true p c, fun y => ?_⟩
      simp [Circuit.eval, pair, hp, hc, funext_iff]
  obtain ⟨c,hc⟩ := disj (univ.filter fun x => f x = true)
  refine ⟨c,funext fun y => ?_⟩
  have spec : c.eval y = true ↔ f y = true := by simpa using hc y
  exact Bool.eq_iff_iff.mpr spec

theorem has_cost (f : (I → Bool) → Bool) :
    ∃ s : ℕ, ∃ c : Circuit I, c.eval = f ∧ c.gates = s := by
  obtain ⟨c,hc⟩ := realizable f
  exact ⟨_, c,hc,rfl⟩

/-- Least number of AND, OR and NOT gates with reuse. -/
def L (f : (I → Bool) → Bool) := Nat.find (has_cost f)

theorem L_le (c : Circuit I) : L c.eval ≤ c.gates :=
  Nat.find_min' (has_cost c.eval) ⟨c,rfl,rfl⟩

/-- Literal statement of the hazard condition. Both Boolean resolutions
must be tested at each unknown input. The output is a three-valued circuit. -/
def Safe (k : ℕ) (f : (I → Bool) → Bool) (c : Circuit I) : Prop :=
  c.eval = f ∧ ∀ w : I → Option Bool,
    (univ.filter fun i => w i = none).card ≤ k →
    ∀ v : Bool, c.run w = some v ↔
      ∀ x : I → Bool, (∀ i b, w i = some b → x i = b) → f x = v

theorem theorem_two (k : ℕ) (e : Circuit I) :
    ∃ h : E I, h.size ≤ 2 * factor k * (e.size + 1) * (Fintype.card I + 1)^2 ∧
      Correct k e h ∧ Safe k e.eval h.realize := by
  obtain ⟨h,hs,hc⟩ := compile k e
  refine ⟨h,hs.trans ?_,hc,?_,?_⟩
  · rw [mul_comm 2 (factor k), mul_assoc (factor k) 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  · exact funext fun x => (h.realize_eval x).trans (hc.1 x)
  · intro w hw v
    exact (h.realize_run w v).trans (hc.2 w hw v)

/-- The factor is chosen once. The exponent in the polynomial is absolute.
The circuit uses ordinary gates even on negative input literals. -/
theorem journal_question :
    ∃ φ : ℕ → ℕ, ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool),
      ∃ c : Circuit (Fin n),
        c.size ≤ φ k * (L f + n + 3) * (n + 1)^2 ∧ Safe k f c := by
  refine ⟨fun k => 2 * factor k + 1, ?_⟩
  intro n k f
  obtain ⟨e,he,hs⟩ := Nat.find_spec (has_cost f)
  change e.gates = L f at hs
  obtain ⟨h,hsize,_,hcorrect⟩ := theorem_two k e
  rw [he] at hcorrect
  refine ⟨h.realize, ?_, hcorrect⟩
  have hn := e.size_le
  rw [Fintype.card_fin, hs] at hn
  rw [Fintype.card_fin] at hsize
  have hmore : n ≤ (L f + n + 3) * (n + 1)^2 :=
    le_trans (by omega : n ≤ L f + n + 3)
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  have hs' := h.realize_size
  rw [Fintype.card_fin] at hs'
  apply hs'.trans
  rw [add_mul, one_mul, add_mul]
  exact Nat.add_le_add (hsize.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (by omega)))) hmore

#print axioms L_le
#print axioms theorem_two
#print axioms journal_question

end
end Hazard
