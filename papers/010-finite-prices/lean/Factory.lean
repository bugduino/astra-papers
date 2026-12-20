import FactoryProb
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {m q h l d e z j y t k R b a g ell u w r : ℕ}
variable (s : Factory m q h l d e z j y t k R b a g ell u w r)
variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq J]
variable {p : Plans m q t d l} {c f : Astra.Line k t b}
variable (G : Groups (Fin m) Q) (cap : ∀ i, (G i).card ≤ 16384)

theorem Factory.exceptions (peel : Peel G 160 100 h) (vp : Valid e p) (vc : Lines c f)
    (tap : Fin q → Addresses k b a → J) (inj : ∀ i, Function.Injective (tap i)) :
    Rate (fun v =>
      let N := nullspace (s.panel G cap p c f tap v).rows
      ¬(Apart N h ∧ Robust N g ell R h)) (2/2^r) := by
  refine joint (P:=fun v : Header m d l t J =>
    let N := nullspace (s.panel G cap p c f tap v).rows
    Apart N h ∧ Robust N g ell R h) (s.walk vp) (s.table vc tap inj) ?_
  intro x y hx hy
  exact wide_good G cap peel (p x) (byTap c f tap y) s.wide hx.1 hx.2 s.ratio hy
    (by rw [Fintype.card_fin]; exact s.gap)
#print axioms Factory.exceptions
end
end Astra.Finite
