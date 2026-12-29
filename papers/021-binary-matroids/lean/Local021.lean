import Character021
import Pair021
import Features021
import Groups021
import Scales021

noncomputable section
namespace StrictRank
open Finset Matrix Features021 Groups021
open scoped Classical Matrix
variable {E B I : Type} [Fintype E] [Fintype B] [DecidableEq E]
variable {d u H : ℕ} {p δ : ℝ}

private theorem mem_atom {U V : Type} [Fintype U]
    (x : U → V) (A : Finset (U → V)) (S : Finset U) (w : U → V) :
    x ∈ Cells021.atom A S w ↔ x ∈ A ∧ ∀ e ∈ S, x e = w e := by
  exact mem_filter

theorem atomBound (i : Cell E B u d H p δ)
    {A : Finset (Word E B)} (hs : A ⊆ points i) (ha : ((points i).card : ℝ) ≤ δ * A.card)
    (hp : 0 < p) {S : Finset E} (dis : Disjoint (pins i).1.val S) (z : Word S B) :
    ((A.filter fun x => subword S x = z).card : ℝ) ≤
      2 * δ * A.card / p^S.card := by
  let w : Word E B := fun e => if h : e ∈ S then z ⟨e,h⟩ else 0
  have sub : A.filter (fun x => subword S x = z) ⊆ Cells021.atom (points i) S w := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [mem_atom]
    refine ⟨hs hx, fun e hm => ?_⟩
    rw [show w e = z ⟨e,hm⟩ by simp [w,hm]]
    exact congrFun he ⟨e,hm⟩
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub))
    (by positivity : 0 ≤ p ^ S.card)).trans ?_
  exact ((cellGood i).2.2.2.1 S dis w).trans (by linarith)

omit [DecidableEq E] in
theorem agree (i : Cell E B u d H p δ) {x z : Word E B} (hx : x ∈ points i)
    (hz : z ∈ points i) {e : E} (he : e ∈ (pins i).1.val) : x e = z e :=
  ((cellGood i).2.1 x hx ⟨e,he⟩).trans ((cellGood i).2.1 z hz ⟨e,he⟩).symm

theorem expose (i j : Cell E B u d H p δ)
    (test : I → E → Bit) (tw : I → Word E B → Bit) (T : Finset I) :
    let S := edge test T \ ((pins i).1.val ∪ (pins j).1.val)
    ∃ (a b : Word E B → ℝ), (∀ x, |a x| ≤ 1) ∧ (∀ y, |b y| ≤ 1) ∧
      ∀ x ∈ points i, ∀ y ∈ points j, chars test tw T x y =
      a x * b y * walsh S B (subword S x) (subword S y) := by
  obtain ⟨x₀,hx₀⟩ := (cellGood i).1
  obtain ⟨y₀,hy₀⟩ := (cellGood j).1
  let S := (pins i).1.val
  let U := (pins j).1.val
  let F := S ∪ U
  let K := edge test T
  let D := K \ F
  let L := K ∩ F
  let a := fun x : Word E B => ∑ e ∈ L \ S, dotB (x e) (y₀ e)
  let b := fun y : Word E B => (∑ k ∈ T, tw k y) + ∑ e ∈ L ∩ S, dotB (x₀ e) (y e)
  refine ⟨fun x => signBit (a x),fun y => signBit (b y),fun _ => (sign_abs _).le,
    fun _ => (sign_abs _).le,?_⟩
  intro x hx y hy
  let f := fun e => dotB (x e) (y e)
  have h1 : a x = ∑ e ∈ L \ S, f e := by
    apply sum_congr rfl
    intro e he
    obtain ⟨hl,hn⟩ := mem_sdiff.mp he
    have hu := (mem_union.mp (mem_inter.mp hl).2).resolve_left hn
    simp only [f,agree j hy₀ hy hu]
  have h2 : b y = (∑ k ∈ T, tw k y) + ∑ e ∈ L ∩ S, f e := by
    unfold b
    congr 1
    exact sum_congr rfl fun e he => congrArg (fun q => dotB q (y e))
      (agree i hx₀ hx (mem_inter.mp he).2)
  have h3 : (∑ e ∈ D, f e) + ∑ e ∈ L, f e = ∑ e ∈ K, f e := by
    rw [← sum_union (disjoint_sdiff_inter K F),show D ∪ L = K by ext; simp [D,L]; tauto]
  have h4 : (∑ e ∈ L \ S, f e) + ∑ e ∈ L ∩ S, f e = ∑ e ∈ L, f e := by
    rw [← sum_union (disjoint_sdiff_inter L S),show L \ S ∪ (L ∩ S) = L by ext; simp; tauto]
  rw [chars_expand]
  change signBit _ * signBit (∑ e ∈ K, f e) = signBit (a x) * signBit (b y) *
    signBit (dotW (subword D x) (subword D y))
  rw [subword_dot,← h3,← h4,h1,h2,sign_mul,sign_mul,sign_mul]
  change _ = _ * signBit (∑ e ∈ D, f e)
  ring


private theorem shrink (s : ℕ) (hs : 1 ≤ s) (l : ℕ) (hl : 2 ≤ l)
    (a b p δ c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hδ : 0 < δ)
    (hc : 1 ≤ c) (h : 4*c*δ*(l:ℝ)^64 ≤ p) (hd : 1 ≤ 4*c*δ)
    (z : ℝ) (e : z^2 ≤
      (2*δ*a/p^s*a) * (((l:ℝ)^128)^s * (2*δ*b/p^s*b))) :
    2*c*|z| ≤ a*b := by
  have bound : 4*c*δ*((l:ℝ)^64)^s ≤ p^s :=
    calc
      _ ≤ (4*c*δ)^s*((l:ℝ)^64)^s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using pow_le_pow_right₀ hd hs
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h _
  have ep : (((l:ℝ)^128)^s) = (((l:ℝ)^64)^s)^2 := by
    rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; omega
  rw [ep] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left e (sq_nonneg (2*c))
    _ = (4*c*δ*((l:ℝ)^64)^s / p^s)^2 * (a*b)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr bound))

theorem oscillation (i j : Cell E B u d H p δ) (test : I → E → Bit)
    (tw : I → Word E B → Bit) (T : Finset I)
    {A D : Finset (Word E B)}
    (hi : A ⊆ points i) (hj : D ⊆ points j)
    (ha : ((points i).card : ℝ) ≤ δ * A.card)
    (hb : ((points j).card : ℝ) ≤ δ * D.card)
    (l : ℕ) (hl : 2 ≤ l) (card : 2^Fintype.card B = l^128)
    (c : ℝ) (hc : 1 ≤ c) (hp : 0 < p) (hδ : 1 ≤ δ)
    (h : 4*c*δ*(l:ℝ)^64 ≤ p)
    (ht : ¬ edge test T ⊆ (pins i).1.val ∪ (pins j).1.val) :
    2*c*|∑ x ∈ A, ∑ y ∈ D, chars test tw T x y| ≤ (A.card : ℝ)*D.card := by
  let S := edge test T \ ((pins i).1.val ∪ (pins j).1.val)
  have hs : 1 ≤ S.card := card_pos.mpr (sdiff_nonempty.mpr ht)
  have di : Disjoint (pins i).1.val S := by
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp h₂).2 (mem_union.mpr (Or.inl h₁))
  have dj : Disjoint (pins j).1.val S := by
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp h₂).2 (mem_union.mpr (Or.inr h₁))
  obtain ⟨a,b,aa,bb,eq⟩ := expose i j test tw T
  have hd : 0 < δ := by linarith
  letI : DecidableEq ↥S := fun _ _ => Classical.propDecidable _
  have he := pair_project (walsh S B) (fun x y => walshOrth x y) A D (subword S) a b aa bb (2*δ*A.card/p^S.card) (2*δ*D.card/p^S.card)
    (by positivity) (atomBound i hi ha hp di) (atomBound j hj hb hp dj)
  have hcard : (Fintype.card (Word S B) : ℝ) = ((l:ℝ)^128)^S.card := by
    simp only [Word, Bit,Fintype.card_fun,ZMod.card,Fintype.card_coe,card,Nat.cast_pow]
  rw [hcard] at he
  rw [show (∑ x ∈ A, ∑ y ∈ D, chars test tw T x y) =
      ∑ x ∈ A, ∑ y ∈ D, a x * b y * walsh S B (subword S x) (subword S y) from
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => eq x (hi hx) y (hj hy)]
  exact shrink _ hs l hl A.card D.card p δ c (by positivity) (by positivity) hp hd hc h
    (by nlinarith) (∑ x ∈ A, ∑ y ∈ D, a x * b y * walsh S B (subword S x) (subword S y)) he
