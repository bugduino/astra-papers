import Emit
import Strong

/-!
The stronger size bound directly on lists of numbered instructions.
The cost attached to the conversion is the label-probe bound of Emit.
It begins with the chosen shared expression and excludes the synthesis
of that expression.
-/
namespace Hazard.Emit

theorem strong_program :
    ∃ d : ℕ, ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ e : Circuit (Fin n),
      ∃ p : List (Op (Fin n)), valid p ∧
        p.length ≤ 2^(d*k) * (n+1)^d * (e.size+1) ∧
        (∀ x : Fin n → Bool, signal p (fun i => some (x i)) = some (e.eval x)) ∧
        ∀ w : Word (Fin n), (stars w).card ≤ k → ∀ v : Bool,
          signal p w = some v ↔ ∀ x, Ext w x → e.eval x = v := by
  obtain ⟨d,h⟩ := Packing.strong_size
  refine ⟨d,fun n k hk hn e => ?_⟩
  obtain ⟨c,_,_,_,bound,safe⟩ := h n k hk hn e
  obtain ⟨ok,len,_,run⟩ := serialize c
  refine ⟨_,ok,len.trans bound,?_,?_⟩
  · intro x
    rw [run]
    apply (safe.2 _ (by simp) _).mpr
    intro y ext
    rw [show y = x from funext (fun i => ext i _ rfl)]
  · intro w hw v
    rw [run]
    exact safe.2 w hw v

theorem strong_serialization :
    ∃ d : ℕ, ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ e : Circuit (Fin n),
      ∃ c : Circuit (Fin n), Safe k e.eval c ∧
        ∀ eq : Circuit (Fin n) → Circuit (Fin n) → Bool, (∀ x y, eq x y = true ↔ x = y) →
          let budget := 2^(d*k) * (n+1)^d * (e.size+1)
          valid (compile eq c).1 ∧ (compile eq c).1.length ≤ budget ∧
            (compile eq c).2 ≤ 2*budget^2+budget+1 ∧
            ∀ w, signal (compile eq c).1 w = c.run w := by
  obtain ⟨d,h⟩ := Packing.strong_size
  refine ⟨d,fun n k hk hn e => ?_⟩
  obtain ⟨c,_,_,_,bound,safe⟩ := h n k hk hn e
  refine ⟨c,safe,fun eq he => ?_⟩
  obtain ⟨ok,len,cost,sem⟩ := compile_ok eq he c
  exact ⟨ok,len.trans bound,cost.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)) bound) _),sem⟩

#print axioms strong_program
#print axioms strong_serialization

end Hazard.Emit
