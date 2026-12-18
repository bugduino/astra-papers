import Tropical
/-!
A second formulation of the two main bounds and the min-gate corollary using explicit products,
dot products and finite extrema. The statements below depend on the
word formats and program grammars. They expand the accuracy and
cost predicates without using the internal face or rank conditions.
-/
open Astra Finset Classical
namespace LiteralTest
noncomputable section
def Z {n} (F : Finset (Fin n → ℝ)) (x : Fin n → ℝ) :=
  ∑ y ∈ F, ∏ i : Fin n, x i ^ (if y i = 1 then 1 else 0 : ℕ)
def H {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty) (x : Fin n → ℝ) :=
  (F.image (fun y => ∑ i, y i * x i)).max' (ne.image _)

lemma ordinary {n} (F : Finset (Fin n → ℝ)) : Z F = partition F := by
  funext x
  unfold Z partition weight
  apply sum_congr rfl
  intro y _
  apply prod_congr rfl
  intro i _
  split <;> simp_all

lemma actual {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty) : Supports F (H F ne) := by
  intro x
  constructor
  · intro y hy
    exact le_max' _ _ (mem_image_of_mem (fun z => ∑ i, z i * x i) hy)
  · obtain ⟨y,hy,eq⟩ := mem_image.mp (max'_mem (F.image (fun y => ∑ i, y i * x i)) (ne.image _))
    exact ⟨y,hy,eq⟩

/-- At each charge s both universal circuit implications must hold. -/
def full {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty) (bound : ℕ → Prop) :=
  ∀ (s : ℕ) (A : Set ((Fin n → ℝ) → ℝ)) (f : (Fin n → ℝ) → ℝ), f ∈ A →
  (Positive _ s A → ∀ K : ℝ, 1 ≤ K →
    (∀ X, (∀ i, 0 < X i) → Z F X / K ≤ f X ∧ f X ≤ K * Z F X) → bound s) ∧
  (Signed _ s A → ∀ b : ℝ, (∀ X, |H F ne X - f X| ≤ b) → bound s)

theorem table : ∃ n₀, ∀ n ≥ n₀, full (Study.words n) (Study.inhabited n)
    (fun s => n^4 ≤ (2^103*s*(Nat.log 2 n)^3)^3) := by
  refine ⟨Scales.threshold,fun n hn s A f hf => ⟨?_,?_⟩⟩
  · intro cp K hK hyp
    rw [ordinary] at hyp
    exact Study.addition_bound hn cp hf (K:=K) ⟨hK,hyp⟩
  · intro cs b he
    exact Study.signed_bound hn cs hf (actual _ _) he

theorem sat : ∀ ε : ℝ, 0 < ε → ∃ p₀, ∀ p ≥ p₀,
    full (CNF.flagged p) (Study.flagged_inhabited p) (fun s =>
      (5*(p:ℝ)+1)^(4/(1+Real.log 5/Real.log 2)-ε) ≤ s) := by
  intro ε he
  rw [← Study.alpha_identity]
  obtain ⟨p₀,hp₀⟩ := Study.encoded_sat ε he
  refine ⟨p₀,fun p hp s A f hf => ?_⟩
  obtain ⟨g,hg,hc,hs⟩ := hp₀ p hp
  constructor
  · intro cp K hK hyp
    rw [ordinary] at hyp
    exact hg.trans (Nat.cast_le.mpr (hc s A f K cp hf ⟨hK,hyp⟩))
  · intro cs b he'
    exact hg.trans (Nat.cast_le.mpr (hs s A f _ b cs hf (actual _ _) he'))
#print axioms table
#print axioms sat

/- A direct statement on two independent arrays of nonnegative prices.
   No ray, signed circuit or auxiliary support function in the hypotheses. -/
def prices {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty) (a b : Fin n → ℝ) :=
  (F.image (fun y => ∑ i, if y i = 1 then a i else b i)).min' (ne.image _)

def exactPrices {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty)
    (f : (Fin n × Bool → ℝ) → ℝ) :=
  ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
    f (fun p => if p.2 then a p.1 else b p.1) = prices F ne a b

lemma exact_poly {n} {F : Finset (Fin n → ℝ)} {ne : F.Nonempty} {f}
    (h : exactPrices F ne f) (x : Fin n × Bool → ℝ) (hx : ∀ j, 0 ≤ x j) :
    f x = JSS.poly F ne x := by
  let a := fun i => x (i,true)
  let b := fun i => x (i,false)
  have he := h a b (fun i => hx _) (fun i => hx _)
  have hx' : (fun p : Fin n × Bool => if p.2 then a p.1 else b p.1) = x := by
    funext p
    rcases p with ⟨i,_|_⟩ <;> rfl
  have ht : (fun y : Fin n → ℝ => ∑ i, if y i = 1 then a i else b i) =
      fun y => JSS.term y x := by
    funext y
    rw [JSS.term,JSS.positions,sum_image (JSS.pick_inj y).injOn]
    apply sum_congr rfl
    intro i _
    by_cases h : y i = 1 <;> simp [h,JSS.pick,a,b]
  rw [hx'] at he
  simpa only [prices,ht,JSS.poly] using he

theorem min_table : ∃ n₀, ∀ n ≥ n₀, ∀ m s (A : Set ((Fin n × Bool → ℝ) → ℝ)) (f),
    JSS.Circuit _ m s A → f ∈ A → exactPrices (Study.words n) (Study.inhabited n) f →
    n^4 ≤ (2^103*m*(Nat.log 2 n)^3)^3 ∧ m ≤ s :=
  ⟨Scales.threshold,fun _ hn _ _ _ _ hc hf he => JSS.table_bound hn hc hf (exact_poly he)⟩

theorem min_sat : ∀ ε : ℝ, 0 < ε → ∃ p₀, ∀ p ≥ p₀,
    ∀ m s (A : Set ((Fin (5*p+1) × Bool → ℝ) → ℝ)) (f), JSS.Circuit _ m s A → f ∈ A →
    exactPrices (CNF.flagged p) (Study.flagged_inhabited p) f →
    (5*(p:ℝ)+1)^(4/(1+Real.log 5/Real.log 2)-ε) ≤ m ∧ m ≤ s := by
  intro ε he
  rw [← Study.alpha_identity]
  obtain ⟨p₀,hp₀⟩ := JSS.flagged_bound ε he
  exact ⟨p₀,fun _ hp _ _ _ _ hc hf he => hp₀ _ hp _ _ _ _ hc hf (exact_poly he)⟩

#print axioms min_table
#print axioms min_sat
end
end LiteralTest
