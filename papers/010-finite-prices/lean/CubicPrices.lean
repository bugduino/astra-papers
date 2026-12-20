import Bounds10
import CubeSAT
namespace Astra.Finite
noncomputable section
set_option synthInstance.maxSize 4096
open Classical Finset
abbrev Order (X : Type) [Fintype X] := Fin (Fintype.card X) ≃ X
def decode {X : Type} [Fintype X] (live : Nonempty X) (order : Order X) := sampleBy order

lemma fair_rate {X : Type} [Fintype X] (live : Nonempty X) (order : Order X)
    {r : ℕ} {a : ℝ} (hr : 8 ≤ r) (ha : 4*a ≤ r) {P : X → Prop}
    (h : Rate P (6/2^r)) : Rate (P ∘ decode live order) (Real.exp (-a)) :=
  (h.fair order (by positivity)).grow (tail_exp hr ha)

namespace Cubic
variable {i N B : ℕ}
abbrev Trials (i N B : ℕ) := Draws (X i) (I i) (J i N) (D i) B (steps i)
lemma many (i) : 8 ≤ r i := by
  have := pow_pos (vp i) 3
  unfold r; omega

variable (cfg : Setup i) (fit : 4096*M i ≤ N)

theorem Setup.all_prices (cfg : Setup i) (fit : 4096*M i ≤ N) {n k : ℕ}
    {f : Fn (J i N)} {A : Set (Fn (J i N))}
    (c : Shared (J i N) n k A) (out : f ∈ A) (good : Everywhere (cfg.family fit) f) :
    E i*r i < k := by
  refine global_cost (N:=N) (r:=r i) (fun B len K hk hK sm => ?_) c out good
  have h := cfg.result fit len
  haveI := h.live
  obtain ⟨z,hz⟩ := falls (many i) (h.rare K hk hK f sm)
  exact ⟨_,hz⟩

theorem Setup.finite (cfg : Setup i) (fit : 4096*M i ≤ N) (size : N ≤ B)
    (order : Order (Trials i N B)) :
    let price := cfg.price fit B ∘ decode (cfg.result fit size).live order
    (∀ x, Short N B (price x)) ∧
    ∀ K, 1 ≤ K → K ≤ tolerance B → ∀ f, Eligible f B (E i*r i) (r i) →
      Rate (fun x => Success (cfg.family fit) f K (price x)) (Real.exp (-(r i/4:ℝ))) := by
  let law := cfg.result fit size
  refine ⟨fun x => short_prices (law.integer _) ?_,?_⟩
  · intro j
    refine le_trans (law.bounded _ j) (pow_le_pow_right₀ (by norm_num) ?_)
    rw [depthCap,(full fit).1]
    have hn := mp i
    have hh : steps i ≤ M i := by unfold steps M; omega
    exact (price_width (by omega) size (hh.trans (by omega))).trans (Nat.le_succ _)
  · intro K hk hK f sm
    exact fair_rate law.live order (many i) (by linarith) (law.rare K hk hK f sm)
#print axioms Setup.finite
#print axioms Setup.all_prices
end Cubic
end
end Astra.Finite
