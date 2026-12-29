import Ranks021
import Rectangle021
import Parts021

noncomputable section
namespace StrictRank
open Finset Matrix Features021 Groups021 Patterns021 Scales021
open scoped Classical symmDiff Matrix

variable {E B I J : Type} [Fintype E] [Fintype B] [Fintype I]
  {t d l : ℕ}

theorem obstruction (test : I → E → Bit) (tw : I → Word E B → Bit)
    (aff : ∀ a, ∃ (w : Word E B) (c : Bit), ∀ y, tw a y = dotW w y + c)
    (exp : Expansion (edge test) t d (128*d)) (ht : 2*d ≤ t)
    (h : Size (Fintype.card E) (Fintype.card B) (Fintype.card I) (ball I t).card d l)
    (s v : Finset (Word E B))
    (hs : Fintype.card (Word E B) ≤ 2^Fintype.card E * s.card)
    (large : (s.card : ℝ) * ((Fintype.card (Word E B):ℝ) - (ball I t).card) ≤
      score (walsh E B) (trunc (walsh E B) (chars test tw) (ball I t)) (prodM (ind s) (ind v)))
    [Fintype J] (fact : Protected (violations (chars test tw) univ) s v J) :
    l^(8*d) < Fintype.card J := by
  by_contra! hr
  let P := ball I t
  let n := Fintype.card E
  let Y := trunc (walsh E B) (chars test tw) P
  let q := scoreMin n d l
  let L := cost n d l
  let H := mass n d l
  have hc : Fintype.card (Word E B) = (2^Fintype.card B)^n := by
    simp [Word,Bit,Fintype.card_fun,ZMod.card,n]
  have hc' : Fintype.card (Label B) = 2^Fintype.card B := by
    simp [Label,Fintype.card_fun,ZMod.card]
  have g := pin_card E B d
  rw [hc'] at g
  obtain ⟨hp,hp',hd,hq,hb,hsz,hos,hq',hlarge,hsmall⟩ :=
    budgets h hr hc g hs
  have he : ∀ U : Finset (Word E B), H ≤ U.card →
      ∃ i : Cell E B (4*d) d H (p l) (δ l), (points i).Nonempty ∧ points i ⊆ U := by
    apply Features021.extract E B (4*d) d H (p l) (δ l) hp _ hd hb
    · simpa only [hc',Nat.cast_pow,Nat.cast_ofNat] using hsz
    · simpa only [hc',Nat.cast_pow,Nat.cast_ofNat] using hp'
  have dd : 1 ≤ δ l := one_le_pow₀ (by exact_mod_cast (show 1 ≤ l from le_trans (by decide) h.ld))

  let R := walsh E B
  have main := rectangularCost (ι:=J) (violations (chars test tw) univ) s v points H he R Y (by
    unfold R
    rw [walshFrame]
    congr 1
    ext i j
    simp only [Matrix.one_apply]
    by_cases eq : i = j <;> simp [eq])
    q (P.card : ℝ) hq (by positivity)
    (fun x y => (trunc_bounds test tw P x y).1) (fun x y => (trunc_bounds test tw P x y).2)
    (bad test tw t) pins (P.card * (P.card * (L+L))) (badRank test tw h.bits exp)
    (fun i j => paysWindow test tw aff exp ht i j R Y q hq.le
      (compatible i j test tw t l h.ld h.bits (zero_lt_one.trans_le hp) dd hos q hq hq'))
    (hlarge.trans large) fact
  apply (not_lt_of_ge main)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsmall
  exact_mod_cast Nat.add_le_add_right (tableRank test tw h.bits exp h.hd) _

end StrictRank
