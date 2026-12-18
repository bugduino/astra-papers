import Audit
import UniformTest

/-! A homogeneous, squarefree min-plus polynomial with one price per bit value. -/
namespace Astra.JSS
noncomputable section
open Classical Finset
variable {n : ℕ} {F : Finset (V (Fin n))}

abbrev Inputs (n : ℕ) := Fin n × Bool

def pick (y : V (Fin n)) (i : Fin n) : Inputs n := (i, decide (y i = 1))
def positions (y : V (Fin n)) := univ.image (pick y)
def term (y : V (Fin n)) (x : V (Inputs n)) := ∑ j ∈ positions y, x j
def poly (F : Finset (V (Fin n))) (ne : F.Nonempty) (x : V (Inputs n)) :=
  (F.image (fun y => term y x)).min' (ne.image _)

theorem arity (n : ℕ) : Fintype.card (Inputs n) = 2*n := by
  simp [Inputs, Nat.mul_comm]

lemma pick_inj (y : V (Fin n)) : Function.Injective (pick y) :=
  fun _ _ h => congrArg Prod.fst h

theorem degree (y : V (Fin n)) : (positions y).card = n := by
  simp [positions, card_image_of_injective _ (pick_inj y)]

def readBits (E : Finset (Inputs n)) : Bits n := fun i => decide ((i,true) ∈ E)

lemma read_back (hb : Binary F) {y} (hy : y ∈ F) :
    word (readBits (positions y)) = y := by
  funext i
  have he : (i,true) ∈ positions y ↔ y i = 1 := by
    simp [positions,pick]
  rcases hb y hy i with h|h <;> simp [word,readBits,he,h]

theorem term_test (hb : Binary F) (E : Finset (Inputs n)) :
    E ∈ F.image positions ↔ positions (word (readBits E)) = E ∧ word (readBits E) ∈ F := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [read_back hb hy]
    exact ⟨rfl,hy⟩
  · exact fun h => mem_image.mpr ⟨_,h.2,h.1⟩

theorem table_test (E : Finset (Inputs n)) :
    (E ∈ (Study.words n).image positions ↔
      positions (word (readBits E)) = E ∧ (Study.runTest (readBits E)).out) ∧
    (Study.runTest (readBits E)).ticks ≤ 1+6*n+12*n^2+20*n^5 := by
  obtain ⟨ho,ht⟩ := Study.uniform_test (readBits E)
  exact ⟨by rw [term_test (Study.binary n),ho],ht⟩

theorem flagged_test (L : ℕ) (E : Finset (Inputs (5*L+1))) :
    E ∈ (CNF.flagged L).image positions ↔
      positions (word (readBits E)) = E ∧ CNF.flagTest (L:=L) le_rfl (readBits E) := by
  rw [term_test (CNF.binary_flagged L)]
  simp [CNF.flagged,mem_image,word_inj.eq_iff]

/-- False selects v, true selects v-w. -/
def prices (w v : V (Fin n)) (j : Inputs n) : ℝ :=
  v j.1 - if j.2 then w j.1 else 0

lemma term_prices (hb : Binary F) {y} (hy : y ∈ F) (w v : V (Fin n)) :
    term y (prices w v) = (∑ i, v i) - form y w := by
  rw [term,positions,sum_image (pick_inj y).injOn,form,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases hb y hy i with h|h <;> simp [prices,pick,h]

theorem identity (hb : Binary F) (ne : F.Nonempty) (w v : V (Fin n)) :
    poly F ne (prices w v) = (∑ i, v i) - Study.optimum F ne w := by
  have hs : Supports F (Study.optimum F ne) := (Study.support_eq hb ne).mpr rfl
  obtain ⟨hu,y,hy,he⟩ := hs w
  apply le_antisymm
  · rw [← he,← term_prices hb hy]
    exact min'_le _ _ (mem_image_of_mem (fun z => term z (prices w v)) hy)
  · unfold poly
    apply le_min'
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [term_prices hb hz]
    exact sub_le_sub_left (hu z hz) _

theorem split_prices (hb : Binary F) (ne : F.Nonempty) (w : V (Fin n)) :
    let v := fun i => max (w i) 0
    (∀ j, 0 ≤ prices w v j) ∧ poly F ne (prices w v) =
      (∑ i, v i) - Study.optimum F ne w := by
  refine ⟨?_,identity hb ne w _⟩
  rintro ⟨i,b⟩
  cases b <;> simp [prices]

def ray (t : ℝ) (w : V (Fin n)) := prices w (fun _ => t)

theorem ray_formula (hb : Binary F) (ne : F.Nonempty) (w : V (Fin n)) (t : ℝ) :
    poly F ne (ray t w) = (n:ℝ)*t - Study.optimum F ne w := by
  simp [ray,identity hb ne]

lemma ray_positive (w : V (Fin n)) : ∃ T : ℝ, ∀ t ≥ T, ∀ j, 0 < ray t w j := by
  refine ⟨(∑ i, |w i|) + 1, ?_⟩
  rintro t ht ⟨i,b⟩
  have h : |w i| ≤ ∑ j, |w j| :=
    single_le_sum (f:=fun j => |w j|) (fun j _ => abs_nonneg _) (mem_univ i)
  cases b <;> simp only [ray, prices, Bool.false_eq_true, if_false, if_true] <;>
    linarith [abs_nonneg (w i),le_abs_self (w i)]

end
end Astra.JSS
