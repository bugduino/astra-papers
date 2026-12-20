import Words10
import Refine

namespace Astra.Moment
noncomputable section
open Classical Finset
variable {A I L : Type} [Fintype I] [DecidableEq I] [Fintype L] {p : ℕ}

def repeats (w : Fin (2*p) → I) : Prop := ∀ j, ∃ k, w k = w j ∧ k ≠ j
def tiny (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) :=
  univ.filter (fun w : Fin (2*p) → I => repeats w)

lemma few_letters (w : Fin (2*p) → I) (hw : repeats w) : (univ.image w).card ≤ p := by
  let S := univ.image w
  have he (i) (hi : i ∈ S) : 2 ≤ (univ.filter fun k => w k = i).card := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hk,h⟩ := hw j
    have le : ({k,j} : Finset (Fin (2*p))) ⊆ univ.filter fun a => w a = w j := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [hk]
    simpa [h] using card_le_card le
  have up := sum_le_sum he
  rw [sum_const,smul_eq_mul] at up
  simp only [card_filter] at up
  rw [sum_comm] at up
  have eq (j) : (∑ i ∈ S, if w j = i then 1 else 0) = 1 := by
    simp [S]
  simp only [eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at up
  change S.card ≤ p
  omega

lemma word_count (I : Type) [Fintype I] [DecidableEq I] (hp : p ≤ Fintype.card I) :
    (tiny I p).card ≤ (Fintype.card I).choose p * p^(2*p) := by
  let f (s : Finset I) := (univ : Finset (Fin (2*p) → s)).image (fun x i => (x i).val)
  have he : tiny I p ⊆ (powersetCard p (univ : Finset I)).biUnion f := by
    intro w hw
    obtain ⟨s,hs,hh,eq⟩ := exists_subsuperset_card_eq (subset_univ (univ.image w))
      (few_letters w (mem_filter.mp hw).2) (by rwa [card_univ])
    let x (i) : s := ⟨w i,hs (mem_image_of_mem w (mem_univ i))⟩
    exact mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨hh,eq⟩,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  refine ((card_le_card he).trans card_biUnion_le).trans ?_
  have h (s : Finset I) (hs : s ∈ powersetCard p (univ : Finset I)) : (f s).card ≤ p^(2*p) :=
    card_image_le.trans (by simp [Fintype.card_fun,(mem_powersetCard.mp hs).2])
  simpa [card_powersetCard] using sum_le_sum h

lemma moment [Nonempty L] [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
    (Y : L → A) (cen : ∑ l, Y l = 0) (small : ∀ l, ‖Y l‖ ≤ 2)
    (test : A →ₗ[ℝ] ℝ) (budget : ℝ) (hb : 0 ≤ budget) (cost : ∀ x, test x ≤ budget * ‖x‖)
    (hp : p ≤ Fintype.card I) :
    ∑ x : I → L, test ((∑ i, Y (x i))^(2*p)) ≤
      ((Fintype.card I).choose p * p^(2*p) : ℕ) *
        ((Fintype.card (I → L) : ℝ) * (budget*2^(2*p))) := by
  let F (w : Fin (2*p) → I) := ∑ x : I → L, test (word (Y ∘ x) (2*p) w)
  have eq : ∑ x : I → L, test ((∑ i, Y (x i))^(2*p)) = ∑ w, F w := by
    unfold F
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [expand,map_sum]; rfl
  rw [eq]
  have zero (w) (_ : w ∈ (univ : Finset (Fin (2*p) → I))) (no : w ∉ tiny I p) : F w = 0 := by
    simp only [tiny,mem_filter,mem_univ,true_and,repeats] at no
    push_neg at no
    obtain ⟨j,one⟩ := no
    unfold F
    rw [← map_sum,vanish Y cen w j one,map_zero]
  rw [← sum_subset (subset_univ (tiny I p)) zero]
  have max (w) (_ : w ∈ tiny I p) :
      F w ≤ (Fintype.card (I → L) : ℝ) * (budget*2^(2*p)) := by
    have he (x : I → L) (_ : x ∈ (univ : Finset (I → L))) :
        test (word (Y ∘ x) (2*p) w) ≤ budget*2^(2*p) :=
      (cost _).trans (mul_le_mul_of_nonneg_left (norm_word (Y:=Y ∘ x) (fun _ => small _) w) hb)
    simpa [F] using sum_le_sum he
  refine (sum_le_sum max).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast word_count I hp) (by positivity)
end
end Astra.Moment
