import Engine021
import Cube021
import Guard021
import Rectangle021
import Equations021
import Mathlib.Data.Nat.Log

/-!
# Strict factorizations and monotone LPs for the charged cube

The doubled cube has one independent label per directed edge. We pin a bit
of each row block only inside the proof. The conclusions concern the full
table, with no numerical restriction on the positive term.
-/
namespace CubeCases021
noncomputable section
open Finset StrictRank Cube021 Groups021 Scales021
open scoped Classical

variable {k : ℕ} {J K Z : Type} [Fintype J] [Fintype K] [Fintype Z]

variable {B : Type} [Fintype B]
abbrev Labels (k : ℕ) (B : Type) := Word (Edge k) B
def charge (v : Vertex k) : Bit := if v = 0 then 1 else 0
abbrev table (k : ℕ) (B : Type) [Fintype B] := Equations021.M (test (k := k)) charge B
def N (k : ℕ) := 2^k * (2^(k*2^k))^(2*k)
def threshold (k : ℕ) := 2 ^ (k * (2^k)^2 / 16384)

/-- Use a single finite indexing type for the Boolean input coordinates
and for the ordinary nonnegative decomposition. -/
private theorem small {I E : Type} [Fintype I] [Fintype E] {r : ℕ}
    (T : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B]
    (hd : ∀ i, (edge T {i}).card = r) :
    ∃ (A : Type) (_ : Fintype A), Fintype.card A = Fintype.card I * (2^Fintype.card B)^r ∧
      ∃ (a b : A → Word E B → ℝ), (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
        ∀ x y, Equations021.M T σ B x y = ∑ j, a j x * b j y :=
  ⟨Equations021.Ground T B, inferInstance, Equations021.size_regular T B hd,
    Equations021.ordinary T σ B⟩

theorem ordinary (hB : Fintype.card B = k*2^k) :
    ∃ (A : Type) (_ : Fintype A), Fintype.card A = N k ∧
      ∃ (a b : A → Labels k B → ℝ), (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
        ∀ x y, table k B x y = ∑ j, a j x * b j y := by
  obtain ⟨A,inst,hc,h⟩ := small (test (k:=k)) charge B Cube021.degree
  rw [vertex_card,hB] at hc
  exact ⟨A,inst,hc,h⟩

theorem N_formula (k : ℕ) : N k = 2^k * (2^(k*2^k))^(2*k) := rfl

theorem upper (k : ℕ) : N k ≤ 2^(3*k^2*2^k) := Cube021.input_bound k

theorem above_zero (x y : Labels k B) : 0 < table k B x y := Cube021.positive x y

theorem scale (hk : 64 ≤ k) :
    (2^(k*2^k/128))^(8*(2^k/1024)) = threshold k := by
  have hd : 2^k = 1024 * (2^k / 1024) :=
    (Nat.mul_div_cancel' (pow_dvd_pow 2 (by omega : 10 ≤ k))).symm
  have hb : k*2^k/128 = 8*k*(2^k/1024) := by
    conv_lhs => rw [hd]
    rw [show k * (1024*(2^k/1024)) = 128*(8*k*(2^k/1024)) by ring]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [hb,← pow_mul, threshold]
  congr 1
  symm
  apply Nat.div_eq_of_eq_mul_left (by decide)
  conv_lhs => rw [hd]
  ring

private theorem generic {I E : Type} [Fintype I] [Fintype E] {t d l : ℕ}
    (T : I → E → Bit) (σ : I → Bit) (j : B)
    (win : Expansion (edge T) t d (128*d)) (ht : 2*d ≤ t)
    (hn : ∀ F : Finset I, F.Nonempty → F.card ≤ t → (edge T F).Nonempty)
    (sz : Size (Fintype.card E) (Fintype.card B) (Fintype.card I) (ball I t).card d l)
    (f g : Word E B → ℝ) (a b : J → Word E B → ℝ)
    (hf : ∀ x, 0 < f x) (hg : ∀ y, 0 < g y)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i y, 0 ≤ b i y)
    (h : ∀ x y, Equations021.M T σ B x y = f x * g y + ∑ i, a i x * b i y) :
    l^(8*d) < Fintype.card J := by
  have aff (i : I) : ∃ (w : Word E B) (c : Bit), ∀ y, σ i = dotW w y + c :=
    ⟨0, σ i, fun y => by simp [dotW,dotB]⟩
  exact obstruction T (fun i (_ : Word E B) => σ i) aff win ht sz
    (Guard021.pinned E j) univ (Guard021.pinned_card j)
    (Guard021.cube_score T σ t j hn) ⟨f,g,a,b,fun x _ => hf x, fun y _ => hg y,ha,hb,
      fun x _ y _ => h x y⟩

/-- A rank-one term that is positive on the whole product leaves many
additional summands. Only inside the proof do we restrict the rows. -/
theorem protected_lower (hk : 64 ≤ k) (hB : Fintype.card B = k*2^k)
    (f g : Labels k B → ℝ) (a b : J → Labels k B → ℝ)
    (hf : ∀ x, 0 < f x) (hg : ∀ y, 0 < g y)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i y, 0 ≤ b i y)
    (h : ∀ x y, table k B x y = f x * g y + ∑ i, a i x * b i y) :
    threshold k < Fintype.card J := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by rw [hB]; exact Nat.mul_pos (by omega) (by positivity))
  have sz : Size (Fintype.card (Edge k)) (Fintype.card B) (Fintype.card (Vertex k))
      (ball (Vertex k) (2^k/4)).card (2^k/1024) (2^(k*2^k/128)) := by
    rw [hB]
    exact Cube021.size k hk
  rw [← scale hk]
  exact generic test charge j (Cube021.window k) (by omega) Cube021.boundary_ne sz f g a b hf hg ha hb h

/-- Subtracting any positive real constant forces many nonnegative terms. -/
theorem shift_lower (hk : 64 ≤ k) (hB : Fintype.card B = k*2^k) (ε : ℝ) (he : 0 < ε)
    (a b : J → Labels k B → ℝ) (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i y, 0 ≤ b i y)
    (h : ∀ x y, table k B x y - ε = ∑ i, a i x * b i y) : threshold k < Fintype.card J := by
  refine protected_lower hk hB (fun _ => 1) (fun _ => ε) a b (fun _ => one_pos) (fun _ => he) ha hb ?_
  intro x y
  rw [one_mul,← h]
  ring

/-- Every factorization having strictly positive factors throughout is large.
After singling out one term, the remaining index set still exceeds the threshold. -/
theorem strict_lower (hk : 64 ≤ k) (hB : Fintype.card B = k*2^k)
    (a b : J → Labels k B → ℝ) (ha : ∀ i x, 0 < a i x) (hb : ∀ i y, 0 < b i y)
    (h : ∀ x y, table k B x y = ∑ i, a i x * b i y) :
    threshold k + 1 < Fintype.card J := by
  have hn : Nonempty J := by
    by_contra he
    have hh := above_zero (k := k) (B := B) 0 0
    rw [h, sum_eq_zero (fun i _ => (he ⟨i⟩).elim)] at hh
    exact lt_irrefl _ hh
  obtain ⟨j⟩ := hn
  let S := (univ : Finset J).erase j
  have H : threshold k < Fintype.card ↥S := by
    refine protected_lower hk hB (a j) (b j) (fun i : ↥S => a i.val) (fun i => b i.val)
      (ha j) (hb j) (fun i x => (ha i.val x).le) (fun i y => (hb i.val y).le) ?_
    intro x y
    rw [h, sum_coe_sort S (fun i => a i x * b i y), add_comm]
    exact (sum_erase_add univ _ (mem_univ j)).symm
  rw [Fintype.card_coe,show S = univ.erase j by rfl,card_erase_of_mem (mem_univ j),
    card_univ] at H
  omega

/-- Only J counts toward the size. K gives an arbitrary number of free
equalities and Z gives unrestricted auxiliary real coordinates. -/
theorem lp_lower (hk : 64 ≤ k) (hB : Fintype.card B = k*2^k)
    (lp : Equations021.LP (Equations021.Ground (test (k:=k)) B) J K Z)
    (hs : Equations021.separates (test:= test (k := k)) charge lp) :
    threshold k < Fintype.card J + 3 * N k := by
  have cap (I : Type) [Fintype I] (hf : Equations021.Strict (test (k:=k)) charge B I) :
      threshold k < Fintype.card I := by
    obtain ⟨ε,a,b,he,ha,hb,h⟩ := hf
    refine protected_lower hk hB (fun _ => 1) ε a b (fun _ => one_pos) he ha hb ?_
    intro x y
    rw [one_mul]
    exact h x y
  have h := cap _ (Equations021.separator_factor test charge above_zero lp hs)
  rw [Equations021.factor_count, Equations021.size_regular _ _ Cube021.degree,
    vertex_card, hB] at h
  exact h

private theorem k_square (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk hi =>
    rw [pow_succ 2 k]
    nlinarith

/-- Quantitative absorption of the 3N auxiliary terms. For all sufficiently
large k the same threshold dominates every fixed power of the input length. -/
theorem growth {a : ℕ} (hk : 65536 * (a + 1) ≤ k) :
    N k ^ a + 3 * N k ≤ threshold k := by
  let m := 2^k
  let X := k^2*m
  let U := 2^(3*X)
  have hn : N k ≤ U := by
    unfold U X m
    rw [← Nat.mul_assoc]
    exact upper k
  have hm : 0 < m := by unfold m; positivity
  have hu : 0 < U := by unfold U; positivity
  have h1 : N k ^ a ≤ U ^ (a+1) :=
    (Nat.pow_le_pow_left hn a).trans (Nat.pow_le_pow_right hu (by omega))
  have h2 : N k ≤ U ^ (a+1) := hn.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hu (show 1 ≤ a+1 by omega))
  have km : 65536 * (a+1) * k ≤ m :=
    (Nat.mul_le_mul_right k hk).trans (by rw [← pow_two]; exact k_square _ (by omega))
  have hX : 2 ≤ X := by
    have := Nat.mul_le_mul_right k (show 2 ≤ k by omega)
    have hks : 2 ≤ k^2 := by rw [pow_two]; omega
    exact hks.trans (Nat.le_mul_of_pos_right _ hm)
  calc
    _ ≤ 4 * U ^ (a+1) := by omega
    _ = 2 ^ (2 + 3*X*(a+1)) := by
      unfold U
      rw [← pow_mul,pow_add,show (2:ℕ)^2 = 4 by decide]
    _ ≤ threshold k := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 16384)).mpr
      calc
        _ ≤ (X*(a+1) + 3*X*(a+1)) * 16384 := by
          have h : X ≤ X*(a+1) := Nat.le_mul_of_pos_right X (by omega)
          omega
        _ = (65536 * (a+1) * k) * (k*m) := by unfold X; ring
        _ ≤ m * (k*m) := Nat.mul_le_mul_right _ km
        _ = _ := by unfold m; ring

theorem lp_superpoly {a : ℕ} (hk : 65536 * (a + 1) ≤ k)
    (hB : Fintype.card B = k*2^k)
    (lp : Equations021.LP (Equations021.Ground (test (k:=k)) B) J K Z)
    (hs : Equations021.separates (test:= test (k := k)) charge lp) :
    N k ^ a < Fintype.card J := by
  have h := (growth hk).trans_lt (lp_lower (by omega) hB lp hs)
  exact Nat.lt_of_add_lt_add_right h

/-- A direct lower bound in the input length, with base-two integer logs. -/
def bound (n : ℕ) := 2 ^ ((Nat.log 2 n)^2 / (294912 * (Nat.log 2 (Nat.log 2 n))^3))

private theorem enough (k : ℕ) (hk : 64 ≤ k) : 98304*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk hi =>
    rw [pow_succ 2 k]
    omega

theorem log_growth (hk : 64 ≤ k) :
    bound (N k) + 3 * N k ≤ threshold k := by
  let m := 2^k
  let X := k * m^2
  let L := Nat.log 2 (N k)
  let LL := Nat.log 2 L
  have hp : 0 < k := by omega
  have hm : 0 < m := by unfold m; positivity
  have hx : 65536 ≤ X := by
    have H := enough k hk
    have hm' : 65536 ≤ m := by unfold m; omega
    exact hm'.trans ((Nat.le_mul_of_pos_right _ hm).trans (by
      rw [← pow_two]; exact Nat.le_mul_of_pos_left _ hp))
  have hl : L = k + (k*m)*(2*k) := by
    unfold L
    rw [N_formula, ← pow_mul, ← pow_add, Nat.log_pow (by decide)]
  have he : N k = 2^L := by
    rw [hl,N_formula,pow_add,pow_mul 2 (k*m)]
  have ha : L ≤ 3*k^2*m := by
    have H : k ≤ k^2*m := by rw [pow_two]; exact
      (Nat.le_mul_of_pos_right k hp).trans (Nat.le_mul_of_pos_right _ hm)
    rw [hl,show 3*k^2*m = 3*(k^2*m) by ring, show k*m*(2*k) = 2*(k^2*m) by ring]
    omega
  have hb : k ≤ LL := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.le_mul_of_pos_left m hp).trans
      ((Nat.le_mul_of_pos_right _ (show 0 < 2*k by omega)).trans (by omega))
  have hLL : 0 < LL := hp.trans_le hb
  have hs : L^2 / (294912 * LL^3) ≤ X / 32768 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 32768)).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 9*LL^3 by positivity)
    calc
      _ = L^2 / (294912 * LL^3) * (294912*LL^3) := by ring
      _ ≤ L^2 := Nat.div_mul_le_self _ _
      _ ≤ (3*k^2*m)^2 := Nat.pow_le_pow_left ha 2
      _ = X * (9*k^3) := by unfold X; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 3))
  have hn : L ≤ X/32768 := by
    apply ha.trans
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 32768)).mpr
    calc
      _ = k*m*(98304*k) := by ring
      _ ≤ k*m*m := Nat.mul_le_mul_left _ (enough k hk)
      _ = X := by unfold X; ring
  have low : bound (N k) ≤ 2^(X/32768) := Nat.pow_le_pow_right (by decide) hs
  have high : N k ≤ 2^(X/32768) := he.le.trans (Nat.pow_le_pow_right (by decide) hn)
  calc
    _ ≤ 4 * 2^(X/32768) := by omega
    _ = 2^(2 + X/32768) := by rw [pow_add,show (2:ℕ)^2 = 4 by decide]
    _ ≤ threshold k := Nat.pow_le_pow_right (by decide) (show 2 + X/32768 ≤ X/16384 by omega)

/-- The superpolynomial bound in the Boolean input length. -/
theorem lp_log (hk : 64 ≤ k) (hB : Fintype.card B = k*2^k)
    (lp : Equations021.LP (Equations021.Ground (test (k:=k)) B) J K Z)
    (hs : Equations021.separates (test:= test (k := k)) charge lp) :
    bound (N k) < Fintype.card J :=
  Nat.lt_of_add_lt_add_right ((log_growth hk).trans_lt (lp_lower hk hB lp hs))

theorem strict_superpoly {a : ℕ} (hk : 65536 * (a + 1) ≤ k)
    (hB : Fintype.card B = k*2^k)
    (u v : J → Labels k B → ℝ) (hu : ∀ i x, 0 < u i x) (hv : ∀ i y, 0 < v i y)
    (h : ∀ x y, table k B x y = ∑ i, u i x * v i y) : N k ^ a < Fintype.card J := by
  have H := strict_lower (by omega) hB u v hu hv h
  have hl := growth hk
  omega

end
end CubeCases021
