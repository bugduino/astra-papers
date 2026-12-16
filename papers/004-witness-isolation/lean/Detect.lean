import Sources
namespace Iso
noncomputable section

variable {P I J : Type} {m l b : ℕ} {C : ℝ} (h : V P × V J → Bool)
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def localCost (n b l q : ℕ) := b + Ret.solveCost n (b+(l+q))

theorem local_tests (M : Machines h I m l b C) :
    LocalTests (pos h) (neg h) (operate h M) (scoreAt h l)
      (loss h (localCost (Fintype.card (I ⊕ J)) b l (Fintype.card J))) := by
  intro u R s i x v
  let e (a : V P) := (group (Function.update u i a),s (M R).s)
  have hc : Net (ports (id : V P → V P)) b (outputBank (fun a => (M R).rows (e a))) := by
    have hg : ∀ f, reads (Fin m × P) (Fin (M R).s) f →
        freeWire (ports (id : V P → V P)) (fun a => f (e a)) := by
      rintro _ (⟨⟨j,k⟩,rfl⟩|⟨j,rfl⟩)
      · by_cases he : j = i
        · subst j
          exact .inl ⟨k,by funext a; simp [e,group]⟩
        · exact .inr ⟨u j k,by funext a; simp [e,group,Function.update_of_ne he]⟩
      · exact .inr ⟨s (M R).s j,rfl⟩
    apply ((M R).small.subst e hg).out
    rintro g ⟨ij,rfl⟩
    exact .inl ⟨_,⟨ij,rfl⟩,rfl⟩
  obtain ⟨f,hf,hs⟩ := test_net _ (region v (mark h x)) hc
  have hn : Sig (ports id) (localCost (Fintype.card (I ⊕ J)) b l (Fintype.card J)) f := by
    apply hf.allow
    unfold localCost Ret.solveCost
    have hr := Nat.mul_le_mul_right (Ret.stepCost (Fintype.card (I ⊕ J)))
      (Nat.add_le_add_right (M R).range (l+Fintype.card J))
    omega
  have he (a : V P) : bit (f a = true) =
      scoreAt h l (operate h M (Function.update u i a) R s) x v := by
    simp only [hs, region_iff, scoreAt,operate,score_iff,e]
  exact ⟨⟨f,hn⟩,fun z => congrArg₂ (· - ·) (he (pos h z)) (he (neg h z))⟩

theorem weak_tests {k t : ℕ} [NeZero t] (hk : 0 < k)
    (hd : 3*k+t ≤ Fintype.card I)
    (M : Machines h I m (2*k+t) b C) {τ η : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) (hp : 0 < η)
    (hc : 0 ≤ C)
    (gap : ((1+Fintype.card (I ⊕ J)*(Fintype.card (I ⊕ J)+1):ℕ):ℝ) +
      (m:ℝ)*(τ*((1+1/(k:ℝ))/t)+τ^2) + τ*(m*(m*(2*η))) <
      τ*(m*(C / Fintype.card (I ⊕ J) * (1-1/(k:ℝ))))) (p : D (Challenges h)) :
    ∃ c, p.E (loss h (localCost (Fintype.card (I ⊕ J)) b (2*k+t) (Fintype.card J)) c)
      ≤ -2*η := by
  apply distinguish (pos h) (neg h) (tags I k t) (tapes (b+1)) (operate h M)
    (scoreAt h (2*k+t)) _ p (Ret.card _) ht hs hp _ _ (promised J C) _
    (final_pay h M) (local_tests h M) gap
  · intro y x a
    unfold scoreAt
    rw [abs_of_nonneg (bit_bounds _).1]
    exact (bit_bounds _).2
  · intro y x
    exact tag_upper _ (fiber_flat y (mark h x)) hk t
  · unfold promised
    rw [D.mul]
    exact mul_le_mul_of_nonneg_left (tag_lower hk t hd) (by positivity)
end
end Iso
