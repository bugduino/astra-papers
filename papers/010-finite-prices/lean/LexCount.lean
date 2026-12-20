import LexCells
namespace Astra.Finite.Lex
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {d : ℕ} {a b : V I} {q r : List (V I)}
variable {l : Ledger I} {f g : Fn I} {u v : Angles I} {E : Finset (V I)}
variable {D : Type} [Fintype D] [Nonempty I] {ell R h k g' c p r' : ℕ}

lemma impossible {m s : ℕ} (hm : 0 < m) (hh : h ≤ m) (hr : 2 ≤ p)
    (tail : 2*m*(p+k/ell) ≤ d*h)
    (space : 2^(d+g'+p) ≤ s)
    (inequality : (m:ℝ)^d * s ≤
      (m:ℝ)^d * ((2:ℝ)^d * 2^g') + s * (2^((k/ell):ℕ) * ((m:ℝ)-h/2)^d)) :
    False := by
  have he := half_life hm hh tail
  rw [pow_add] at he
  have hv : (2:ℝ)^d * 2^g' * 2^p ≤ s := by
    rw [←pow_add,←pow_add]; exact_mod_cast space
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
  have hs : (0:ℝ) < s := by exact_mod_cast (Nat.two_pow_pos _).trans_le space
  have ht : (0:ℝ) < m := by exact_mod_cast hm
  have htt := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (m:ℝ)^d*s)
  linarith only [htt, mul_le_mul_of_nonneg_left inequality (by positivity : 0 ≤ (2:ℝ)^p),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (m:ℝ)^d),
    mul_le_mul_of_nonneg_left he hs.le,show 0 < (m:ℝ)^d*s by positivity]

theorem cost (H : D → V I) (far : Apart (nullspace H) h)
    (rob : Robust (nullspace H) g' ell R h)
    (margin : 2 ≤ p)
    (lim : Limits (Fintype.card I) c h ell R g' d r' p)
    (flat : ∀ j, Flat E (H j)) (hb : Binary E) (hs : Supports E f)
    (space : 2^(d+g'+p) ≤ E.card) {net : List (Fn I)} (hn : Network net f) :
    ell*p < net.length := by
  by_contra! hsmall
  obtain ⟨l,ok,hlen,u,wu,hu⟩ := issue hn
  let bits (v : E) (i : I) := decide (v.val i = 1)
  have he (v : E) : word (bits v) = v.val := by
    funext j
    rcases hb v.val v.property j with h|h <;> norm_num [word,bits,h]
  let pack := fun (a : Fin d → I) (v : E) => bits v ∘ a
  have hw (a : Fin d → I) (v : E) (_ : True) :
      ∃ q ∈ cell (check H) a (pack a v), u q = v.val := by
    obtain ⟨q,hq,w⟩ := recover hs hu H flat hb (bits v) (by rw [he]; exact v.property) a
    exact ⟨q,hq,w.trans (he _)⟩
  have z := rare far rob lim.cost lim.block lim.price lim.size
    (fun v : E => v.val) Subtype.val_injective l ok.1 hlen.le _ wu
    pack (cell (check H)) (fun v => ⟨_,locked ok H,visit ok _ (bits v) d⟩)
    (fun _ => True) hw
  have tail : 2*Fintype.card I*(p+net.length/ell) ≤ d*h :=
    (Nat.mul_le_mul_left _ (by have := Nat.div_le_of_le_mul hsmall; omega :
      p+net.length/ell ≤ p+3*(10*p))).trans lim.tail
  refine impossible Fintype.card_pos lim.size margin tail space ?_
  simpa [ntrue,Fintype.card_fun] using z
#print axioms cost
end
end Astra.Finite.Lex
