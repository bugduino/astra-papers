import Support021
import Restore021
import Ranks021
import Rectangle021
import Parts021

noncomputable section
namespace StrictRank
open Finset Matrix Features021 Groups021 Patterns021 Scales021
open scoped Classical symmDiff Matrix

variable {E B I J : Type} [Fintype E] [Fintype B] [Fintype I]
  {t d l : ℕ}

variable {n b m c r D g : ℕ}
theorem support_budget (h : Size n b m c d l) (hr : r ≤ l^(8*d)) (hD : D = (2^b)^n)
    (hg : g ≤ 2^n * (2^b)^d) :
    let Z := g * (g * (c * (c * (cost n d l + cost n d l))))
    Z ≤ l^(128*n-8192*d) ∧
    Z + r * mass n d l + r * mass n d l ≤ l^(128*n-4*d) ∧
    (l^(128*n-8192*d) + r * (g * (g * (c * (c * (cost n d l + cost n d l)))))) *
      (D^3 * c^2) < (l^(256*n - 384*d))^2 := by
  intro Z
  have hd := h.hd
  have hn := h.hn
  have hl := h.ld
  have hl1 : 1 ≤ l := by omega
  have d0 : D = l^(128*n) := by rw [hD, h.bits, pow_mul]
  have g0 : g ≤ l^(130*d) := by
    refine hg.trans ?_
    rw [h.bits]
    calc
      _ ≤ l^(2*d) * (l^128)^d := Nat.mul_le_mul_right _ h.index
      _ = _ := by rw [← pow_mul, ← pow_add, show 2*d + 128*d = 130*d by omega]
  have double : cost n d l + cost n d l ≤ l^(128*(n-128*d)+1) := by
    rw [← two_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hl
  let t := 128*(n-128*d) + 1
  let u := 8*d + (130*d + (130*d + (2 + (2 + t))))
  have zu : Z ≤ l^u := by
    refine le_trans (Nat.le_mul_of_pos_left Z (show 0 < l^(8*d) from pow_pos (by omega) _)) ?_
    unfold u Z
    simp only [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul g0 (Nat.mul_le_mul g0
      (Nat.mul_le_mul h.terms (Nat.mul_le_mul h.terms double))))
  let v := 128*n-8192*d
  have uv : u ≤ v := by unfold u v t;omega
  have zv : Z ≤ l^v := zu.trans (pow_le_pow_right₀ hl1 uv)
  refine ⟨zv,?_,?_⟩
  · have st : r * mass n d l ≤ l^(128*n-8*d) := by
      unfold mass
      apply le_trans (Nat.mul_le_mul_right _ hr)
      rw [← pow_add]
      exact pow_le_pow_right₀ hl1 (by omega)
    have z' : Z ≤ l^(128*n-8*d) := zv.trans (pow_le_pow_right₀ hl1 (by unfold v; omega))
    calc
      _ ≤ 4 * l^(128*n-8*d) := by omega
      _ ≤ l^2 * l^(128*n-8*d) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl 2)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hl1 (by omega)
  have right : r * (g * (g * (c * (c * (cost n d l + cost n d l))))) ≤ l^u := by
    unfold u
    simp only [pow_add]
    exact Nat.mul_le_mul hr (Nat.mul_le_mul g0 (Nat.mul_le_mul g0
      (Nat.mul_le_mul h.terms (Nat.mul_le_mul h.terms double))))
  calc
    _ ≤ (l^v + l^v) * ((l^(128*n))^3 * (l^2)^2) := by
      rw [d0]
      exact Nat.mul_le_mul (Nat.add_le_add le_rfl (right.trans (pow_le_pow_right₀ hl1 uv)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.terms _))
    _ ≤ l^(v+1) * ((l^(128*n))^3 * (l^2)^2) := by
      apply Nat.mul_le_mul_right
      rw [← two_mul, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hl
    _ < _ := by
      simp only [← pow_mul, ← pow_add]
      apply pow_lt_pow_right₀ (show 1 < l by omega)
      unfold v
      omega

theorem support (test : I → E → Bit) (tw : I → Word E B → Bit)
    (aff : ∀ a, ∃ (w : Word E B) (c : Bit), ∀ y, tw a y = dotW w y + c)
    (exp : Expansion (edge test) t d (128*d)) (ht : 2*d ≤ t)
    (h : Size (Fintype.card E) (Fintype.card B) (Fintype.card I) (ball I t).card d l)
    [Fintype J] (hr : Fintype.card J ≤ l^(8*d))
    (a b : J → Word E B → ℝ) (ha : ∀ j x, 0 ≤ a j x) (hb' : ∀ j x, 0 ≤ b j x)
    (small : (mask (trunc (walsh E B) (chars test tw) (ball I t))
      (Matrix.of fun x y => ∑ j, a j x * b j y)).rank ≤ l^(128*Fintype.card E-8192*d)) :
    let Y := trunc (walsh E B) (chars test tw) (ball I t)
    let n := Fintype.card E
    (∀ j, (mask Y (prodM (fun x => if a j x ≠ 0 then 1 else 0)
                   (fun y => if b j y ≠ 0 then 1 else 0))).rank ≤ l^(128*n-4*d)) ∧
    ∃ (w v : Word E B → ℝ),
      (univ.filter fun i => w i = 0).card ≤ Fintype.card J * mass n d l ∧
      (univ.filter fun i => v i = 0).card ≤ Fintype.card J * mass n d l ∧
      ∀ j, (mask Y (prodM (w * a j) (v * b j))).rank ≤ l^(128*n-8192*d) := by
  dsimp only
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
  obtain ⟨hp,hp',hd,hq,hb,hsz,hos,hq',_,_⟩ :=
    budgets h hr hc g (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))
  have he : ∀ U : Finset (Word E B), H ≤ U.card →
      ∃ i : Cell E B (4*d) d H (p l) (δ l), (points i).Nonempty ∧ points i ⊆ U := by
    apply Features021.extract E B (4*d) d H (p l) (δ l) hp _ hd hb
    · simpa only [hc',Nat.cast_pow,Nat.cast_ofNat] using hsz
    · simpa only [hc',Nat.cast_pow,Nat.cast_ofNat] using hp'
  have dd : 1 ≤ δ l := one_le_pow₀ (by exact_mod_cast (show 1 ≤ l from le_trans (by decide) h.ld))

  let R := walsh E B
  obtain ⟨zv,zt,num⟩ := support_budget h hr hc g
  have main := supportBound points H he R Y (by
    unfold R
    rw [walshFrame]
    congr 1
    ext i j
    simp only [Matrix.one_apply]
    by_cases eq : i = j <;> simp [eq])
    q (P.card : ℝ) hq (by positivity)
    (fun x y => (trunc_bounds test tw P x y).1)
    (bad test tw t) pins (P.card * (P.card * (L+L))) (badRank test tw h.bits exp)
    (fun i j => paysWindow test tw aff exp ht i j R Y q hq.le
      (compatible i j test tw t l h.ld h.bits (zero_lt_one.trans_le hp) dd hos q hq hq'))
    a b ha hb'
  obtain ⟨w,v,h1,h2,h3⟩ := main (by
    unfold q scoreMin
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right small _)) num)
  exact ⟨fun j => (restore Y w v (a j) (b j)).trans
    ((Nat.add_le_add (Nat.add_le_add (h3 j) h1) h2).trans zt),
    w,v,h1,h2,fun j => (h3 j).trans zv⟩
end StrictRank
