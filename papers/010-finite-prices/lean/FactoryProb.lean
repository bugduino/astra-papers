import FactoryBase
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {m q h l d e z j y t k R b a g ell u w r : ℕ}
variable (s : Factory m q h l d e z j y t k R b a g ell u w r)
variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq J]
variable {p : Plans m q t d l} {c f : Astra.Line k t b}
include s in
lemma Factory.walk (vp : Valid e p) :
    Rate (fun x => ¬(Dense (p x) (e+d) ∧ Moment.Wide (p x) R h)) (1/2^r) := by
  have hh := Moment.explicit_lists (s.kp.trans_le s.ratio) s.ample rfl s.rare s.length s.hit
    s.entropy s.spread s.yp s.bases p vp
  rw [←Moment.prefix_count] at hh
  exact @rate_of_card r _ _ _ _ hh
include s in
lemma Factory.table (vc : Lines c f)
    (tap : Fin q → Addresses k b a → J) (inj : ∀ i, Function.Injective (tap i)) :
    Rate (fun z => ¬∀ i, Limit (checks (byTap c f tap z i)) (2*g) u k) (1/2^r) := by
  have hh := random_bank vc tap inj s.scale s.kt s.kb s.ba (by have := s.gp; omega)
    s.few s.support s.budget
  exact @rate_of_card r _ _ _ _ hh

lemma joint {X Y : Type} [Fintype X] [Fintype Y] {A : X → Prop} {B : Y → Prop}
    {P : X × Y → Prop} (ha : Rate (fun x => ¬A x) (1/2^r)) (hb : Rate (fun y => ¬B y) (1/2^r))
    (ok : ∀ x y, A x → B y → P (x,y)) : Rate (fun v => ¬P v) (2/2^r) := by
  rw [show (2:ℝ)/2^r = 1/2^r + 1/2^r by ring]
  refine Rate.union (A:=fun v => ¬A v.1) (B:=fun v => ¬B v.2) ?_
    (by_right fun _ => ha) (by_left fun _ => hb)
  rintro ⟨x,y⟩ hxy
  exact or_iff_not_imp_left.mpr fun h b => hxy (ok x y (not_not.mp h) b)
end
end Astra.Finite
