import FiniteBounds
namespace Astra
noncomputable section
open Classical Finset Submodule Module
variable {I J L : Type} [Fintype I] [Fintype J]

def readList (p : J → I) : V I →ₗ[ℝ] V J where
  toFun w := w ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def checkSet (D : Set (V I)) (p : L → J → I) (A : L → Set (V J)) : Set (V I) :=
  D ∪ {d | ∃ i a, a ∈ A i ∧ d = extend (p i) a}

def Distance (D : Set (V I)) (δ : ℕ) : Prop :=
  ∀ w : V I, (∀ d ∈ D, form w d = 0) → w ≠ 0 →
    δ ≤ (univ.filter fun i => w i ≠ 0).card

def Spreads (p : L → J → I) (R k δ : ℕ) : Prop :=
  ∀ U : Space I, R ≤ finrank ℝ U →
    (∀ w ∈ U, w ≠ 0 → δ ≤ (univ.filter fun i => w i ≠ 0).card) →
    ∃ i, k ≤ finrank ℝ (U.map (readList (p i)))

lemma read_span (p : J → I) (rows : List (V I)) (U : Space I)
    (hu : U ≤ span ℝ {w | w ∈ rows}) :
    U.map (readList p) ≤ span ℝ {w | w ∈ rows.map (readList p)} := by
  apply map_le_iff_le_comap.mpr
  apply hu.trans
  apply span_le.mpr
  intro w hw
  change readList p w ∈ span ℝ _
  exact subset_span (List.mem_map.mpr ⟨w,hw,rfl⟩)

lemma read_count (p : J → I) (rows : List (V I)) (j : J) :
    (rows.map (readList p)).countP (fun w => decide (w j ≠ 0)) =
    rows.countP (fun w => decide (w (p j) ≠ 0)) := by
  induction rows with
  | nil => rfl
  | cons w l ih => simp only [List.map_cons,List.countP_cons,ih]; rfl

/-- Lists may repeat indices. Their local checks need not coincide. -/
theorem assemble {D : Set (V I)} {p : L → J → I} {A : L → Set (V J)}
    {δ g ell k R : ℕ} (dist : Distance D δ) (spread : Spreads p R k δ)
    (localchecks : ∀ i, Obstruction (A i) g ell k) :
    Obstruction (checkSet D p A) g ell R := by
  intro rows hlen hs U hU hker
  by_contra! hdim
  have hd : ∀ w ∈ U, w ≠ 0 → δ ≤ (univ.filter fun i => w i ≠ 0).card :=
    fun w hw => dist _ (fun d hd => hker _ hw _ (Or.inl hd))
  obtain ⟨i,hi⟩ := spread U hdim hd
  refine not_lt.mpr hi (localchecks i (rows.map (readList (p i))) (by simpa using hlen)
    (fun j => by rw [read_count]; exact hs _) _ (read_span _ _ _ hU) ?_)
  rintro _ ⟨w,hw,rfl⟩ a ha
  change form (w ∘ p i) a = 0
  rw [← form_extend]
  exact hker _ hw _ (Or.inr ⟨i,a,ha,rfl⟩)

/-- The table distance is the product of the one-dimensional distances. -/
def gridD (D : Set (V I)) (E : Set (V J)) : Set (V (I × J)) :=
  {d | (∃ i : I, ∃ e ∈ E, d = extend (fun j => (i,j)) e) ∨
       (∃ j : J, ∃ a ∈ D, d = extend (fun i => (i,j)) a)}

theorem grid_distance {D : Set (V I)} {E : Set (V J)} {r s : ℕ}
    (hd : Distance D r) (he : Distance E s) : Distance (gridD D E) (r*s) := by
  intro w hw hn
  have hex : ∃ i j, w (i,j) ≠ 0 := by
    by_contra! h
    exact hn (funext fun x => h x.1 x.2)
  obtain ⟨i,j,hij⟩ := hex
  let row : V J := fun y => w (i,y)
  let A := univ.filter fun y => row y ≠ 0
  have hs : s ≤ A.card := by
    apply he row _ (fun h => hij (congrFun h j))
    intro e he'
    change form (w ∘ (fun y => (i,y))) e = 0
    rw [← form_extend]
    exact hw _ (Or.inl ⟨i,e,he',rfl⟩)
  let B := fun y : J => univ.filter fun x => w (x,y) ≠ 0
  have hr : ∀ y ∈ A, r ≤ (B y).card := by
    intro y hy
    apply hd (fun x => w (x,y)) _ (fun h => (mem_filter.mp hy).2 (congrFun h i))
    intro e he'
    change form (w ∘ (fun x => (x,y))) e = 0
    rw [← form_extend]
    exact hw _ (Or.inr ⟨y,e,he',rfl⟩)
  calc
    r*s ≤ r*A.card := Nat.mul_le_mul_left _ hs
    _ = ∑ _y ∈ A, r := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ A, (B y).card := sum_le_sum hr
    _ = (A.sigma B).card := (card_sigma _ _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun a : Σ _ : J, I => (a.2,a.1))
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sigma.mp ha).2).2⟩
      · rintro ⟨y,x⟩ _ ⟨y',x'⟩ _ h
        simp at h
        simp [h.1,h.2]

#print axioms assemble
#print axioms grid_distance
end
end Astra
