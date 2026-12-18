import TensorCost
namespace Astra.Cert
noncomputable section
open Classical Finset
variable {X J K A B U V : Type} [Fintype J] [Fintype K] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] {w d r : ℕ}

def contract (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ) (y : K) (z : J) (i : B) :=
  ∑ l, b y l * c l i * a l z

def kernel (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    (H : (Fin d → B) → ℤ) (y : Fin d → K) (z : Fin d → J) :=
  ∑ i, (∏ j, contract a b c (y j) (z j) (i j)) * H i

lemma kernel_sum (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    (H : (Fin d → B) → ℤ) (y : Fin d → K) (z : Fin d → J) :
    kernel a b c H y z = ∑ l, ten d b y l * (∑ i, ten d c l i * H i) * ten d a l z := by
  simp only [kernel,contract,Fintype.prod_sum,ten,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  simp only [prod_mul_distrib]
  ring

lemma sandwich_expand (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    (H : (Fin d → B) → ℤ) (f : (Fin d → J) → X → ℤ) (y : Fin d → K) (x : X) :
    sandwichMap a b (fun l => ∑ i, ten d c l i * H i) f y x =
      ∑ z, kernel a b c H y z * f z x := by
  simp only [sandwichMap,transform,kernel_sum,← mul_assoc]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

def embed (p : U → J) (f : U → X → ℤ) (j : J) (x : X) :=
  ∑ i, if p i = j then f i x else 0

lemma embed_known (p : U → J) (hp : Function.Injective p) (f : U → X → ℤ) (w : ℕ) :
    Proves (VectorOK w f) (VectorOK w (embed p f)) w := by
  refine (digit_const (P:=VectorOK w f) w 0).post ?_
  intro x e h h0 j
  by_cases hn : ∃ i, p i = j
  · obtain ⟨i,rfl⟩ := hn
    have he : embed p f (p i) = f i := by
      funext y
      simp [embed,hp.eq_iff]
    rw [he]
    exact h i
  · push_neg at hn
    have he : embed p f j = fun _ => 0 := by
      funext y
      simp [embed,hn]
    rw [he]
    exact h0

theorem encoded_cost (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    (H : (Fin d → B) → ℤ) (p : U → Fin d → J) (q : V → Fin d → K)
    (hp : Function.Injective p) (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r)
    (hk : Fintype.card K ≤ r) (hr : 0 < r)
    (M : V → U → ℤ) (same : ∀ i j, kernel a b c H (q i) (p j) = M i j)
    (f : U → X → ℤ) (w : ℕ) :
    Proves (VectorOK w f) (VectorOK w (fun i x => ∑ j, M i j * f j x)) (w + tensorCost d r w) := by
  let G := fun l => ∑ i, ten d c l i * H i
  let g := sandwichMap a b G (embed p f)
  have he (i : V) : g (q i) = fun x => ∑ j, M i j * f j x := by
    funext x
    unfold g G
    rw [sandwich_expand]
    simp only [embed,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [mul_ite,same]
  refine ((embed_known p hp f w).next (sandwich_cost w a b G _ hj ha hk hr)).post ?_
  intro x e _ h i
  change Known w (fun x => ∑ j, M i j * f j x) x e
  rw [← he i]
  exact h _

#print axioms encoded_cost
end
end Astra.Cert
