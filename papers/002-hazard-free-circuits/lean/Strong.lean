import FastBound
import Fast
import Network

/-!
Study 002, Theorem 1, the stronger size statement. The witness is a
three-valued circuit together with a legal gate order. This theorem
does not assert a time bound for constructing the witness.
-/
namespace Hazard.Packing
noncomputable section
open Fast Network

theorem packed_cost {n k : ℕ} (e : E (Fin n)) (hk : 0 < k) (hn : k ≤ n) :
    Can ∅ (Root e k) (total n k e.size) := by
  let b := width n
  have hb : 1 ≤ b := Nat.succ_pos _
  apply packaged e hk hn hb (enough n)
  intro A _ _ ha hash p
  have h := fixed_partition e hash p hb (by rw [Fintype.card_fin]; exact enough n)
  rw [Fintype.card_fin] at h
  apply h.limit
  unfold fixedCost
  gcongr
  · exact Nat.one_le_pow _ _ (by decide)
  · exact ha

theorem stronger {n k : ℕ} (e : Circuit (Fin n)) (hk : 0 < k) (hn : k ≤ n) :
    ∃ c : Circuit (Fin n), c.size ≤ total n k (e.nnf true).size + n ∧ Safe k e.eval c := by
  obtain ⟨h,hs,hc⟩ := packed_cost (e.nnf true) hk hn
  have force (w : Word (Fin n)) (v : Bool) (hw : (stars w).card ≤ k)
      (he : ∀ x, Ext w x → e.eval x = v) : h.stable w v := by
    apply hc v w
    refine ⟨hw,fun x hx => ?_⟩
    rw [Circuit.nnf_correct,he x hx]
    rfl
  have corr (x : Fin n → Bool) : h.eval x = e.eval x := by
    let w : Word (Fin n) := fun i => some (x i)
    have hw : (stars w).card ≤ k := by simp [stars,w]
    have ext : Ext w x := fun i _ h => Option.some.inj h
    apply stable_sound _ w x _ ext
    apply force w _ hw
    intro y hy
    rw [show y = x from funext (fun i => hy i _ rfl)]
  refine ⟨h.realize,?_,funext (fun x => (h.realize_eval x).trans (corr x)),?_⟩
  · have bound := h.realize_size
    rw [Fintype.card_fin] at bound
    simp only [E.extra,Finset.sdiff_empty] at hs
    exact bound.trans (Nat.add_le_add_right hs _)
  · intro w hw v
    rw [E.realize_run]
    refine ⟨fun h' x hx => ?_,force w v hw⟩
    rw [← corr x]
    exact stable_sound h w x _ hx h'

theorem strong_size :
    ∃ d : ℕ, ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ e : Circuit (Fin n),
      ∃ (c : Circuit (Fin n)) (l : Board (Fin n)), realizes l c ∧
        l.length = c.gates ∧ c.size ≤ 2^(d*k) * (n+1)^d * (e.size+1) ∧ Safe k e.eval c := by
  obtain ⟨a,ha⟩ := total_bound
  refine ⟨a+2,?_⟩
  intro n k hk hn e
  obtain ⟨c,bound,safe⟩ := stronger e hk hn
  obtain ⟨l,hl,eql⟩ := exact_size c
  refine ⟨c,l,hl,eql,bound.trans ?_,safe⟩
  have h := ha n k (e.nnf true).size hk hn
  let A := 2^(a*k) * (n+1)^a
  have hl : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  have p := e.nnf_size true
  have hk2 : 4 ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 2*k by omega)
  calc
    _ ≤ A * (2*(e.size+1)) + A * (n+1)*(e.size+1) := by
      apply Nat.add_le_add (h.trans (Nat.mul_le_mul_left _ (by omega)))
      exact ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hl)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    _ ≤ A * 4 * (n+1)^2 * (e.size+1) := by
      rw [show A*(2*(e.size+1)) + A*(n+1)*(e.size+1) =
        A*(2+(n+1))*(e.size+1) by ring,mul_assoc A 4]
      have h' : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide) _
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ A * 2^(2*k) * (n+1)^2 * (e.size+1) := by gcongr
    _ = _ := by
      unfold A
      rw [add_mul,pow_add,pow_add]
      ring

/-- Explicit quantifier order for the logarithmic instability regime. -/
theorem logarithmic_size (a : ℕ) :
    ∃ d : ℕ, ∀ n k : ℕ, 1 ≤ k → k ≤ n → k ≤ a * Nat.log 2 (n+1) →
      ∀ e : Circuit (Fin n), ∃ (c : Circuit (Fin n)) (l : Board (Fin n)),
        realizes l c ∧ l.length = c.gates ∧
        c.size ≤ (n+1)^d * (e.size+1) ∧ Safe k e.eval c := by
  obtain ⟨C,h⟩ := strong_size
  refine ⟨C*a+C,?_⟩
  intro n k hk hn small e
  obtain ⟨c,l,r,el,b,s⟩ := h n k hk hn e
  refine ⟨c,l,r,el,b.trans ?_,s⟩
  rw [pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left C small)
  apply hh.trans
  rw [← mul_assoc,mul_comm (C*a),pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero _)) _

#print axioms logarithmic_size

#print axioms strong_size
end
end Hazard.Packing
