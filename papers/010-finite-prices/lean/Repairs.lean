import TotalSparse
import Debit

namespace Astra.Finite
noncomputable section
open Classical Finset Submodule Module
variable {I Q : Type} [Fintype I] [Fintype Q] {z a b h : ℕ}

abbrev Groups (I Q : Type) := Q → Finset I
def Hits (G : Groups I Q) (E : Finset I) := univ.filter (fun q => (G q ∩ E).Nonempty)
def solves (G : Groups I Q) (x : V I) := ∀ q, ∑ i ∈ G q, x i = 0

/-- At most a incidences per position. A peel exposes b usable equations. -/
structure Peel (G : Groups I Q) (a b h : ℕ) : Prop where
  load : ∀ i, (univ.filter fun q => i ∈ G q).card ≤ a
  next : ∀ E : Finset I, E.Nonempty → E.card ≤ h →
    ∃ i ∈ E, b ≤ (univ.filter fun q => G q ∩ E = {i}).card

def width (B : Raw I z) (i : I) := (univ.filter fun j => B j i ≠ 0).card
def charge (B : Raw I z) (S : Finset I) := ∑ i ∈ S, width B i
def reserve (G : Groups I Q) (B : Raw I z) (E : Finset I) :=
  ∑ q ∈ Hits G E, charge B (G q)

def Fits (W : Space I) (B : Raw I z) (E : Finset I) :=
  ∀ v ∈ W, ∃ c : V (Fin z), ∀ i ∉ E, ∑ j, c j * B j i = v i

variable {G : Groups I Q} {E : Finset I} {i : I} {B : Raw I z} {W : Space I}

lemma Peel.apart (p : Peel G a b h) (hb : 0 < b) (ker : ∀ x ∈ W, solves G x) :
    Apart W h := by
  intro v hv hn
  let S := univ.filter fun i => v i ≠ 0
  by_contra! h'
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hc⟩ := p.next S ne h'.le
  obtain ⟨q,hq⟩ := card_pos.mp (hb.trans_le hc)
  have he := (mem_filter.mp hq).2
  have t := ker v hv q
  have e : ∑ u ∈ G q ∩ S, v u = ∑ u ∈ G q, v u :=
    sum_subset inter_subset_left fun u hu n => by
      by_contra v'
      exact n (mem_inter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,v'⟩⟩)
  rw [← e,he,sum_singleton] at t
  exact (mem_filter.mp hj).2 t

lemma Peel.cap (p : Peel G a b h) (B : Raw I z) (E : Finset I) :
    reserve G B E ≤ a * density B := by
  calc
    _ ≤ ∑ q : Q, charge B (G q) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ i, (univ.filter fun q => i ∈ G q).card * width B i := by
      unfold charge
      have eq (s : Finset I) : ∑ i ∈ s, width B i = ∑ i, if i ∈ s then width B i else 0 := by
        rw [← sum_filter]; simp
      simp_rw [eq]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,sum_const,smul_eq_mul]
    _ ≤ _ := by
      unfold density
      rw [mul_sum]
      exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (p.load i)

def fill (B : Raw I z) (i : I) (S : Finset I) : Raw I z :=
  fun j u => if u = i then - ∑ v ∈ S, B j v else B j u

lemma fill_fits (zero : ∀ j, B j i = 0) (fit : Fits W B E) (ker : ∀ x ∈ W, solves G x)
    (hi : i ∈ E) {q : Q} (eq : G q ∩ E = {i}) :
    Fits W (fill B i (G q)) (E.erase i) := by
  intro v hv
  obtain ⟨c,hc⟩ := fit v hv
  refine ⟨c,fun j hj => ?_⟩
  by_cases ji : j = i
  · subst j
    simp only [fill,if_true,mul_neg,mul_sum,← sum_neg_distrib]
    rw [sum_comm]
    have h : ∑ u ∈ G q, ∑ t, -(c t * B t u) = ∑ u ∈ G q, if u = i then 0 else -v u := by
      apply sum_congr rfl
      intro u hu
      by_cases ui : u = i
      · subst u
        simp [zero]
      · have ue : u ∉ E := fun e => ui (mem_singleton.mp (eq ▸ (mem_inter.mpr ⟨hu,e⟩ : u ∈ G q ∩ E)))
        simp [ui,sum_neg_distrib,hc _ ue]
    rw [h]
    have mem : i ∈ G q := (mem_inter.mp (show i ∈ G q ∩ E by simp [eq])).1
    have := ker v hv q
    have ht := sum_erase_add _ v mem
    rw [this] at ht
    have e : ∑ u ∈ G q, (if u = i then 0 else -v u) = -∑ u ∈ (G q).erase i, v u := by
      rw [← sum_neg_distrib,← add_zero (∑ u ∈ (G q).erase i, -v u)]
      conv_lhs => rw [← sum_erase_add _ _ mem]
      rw [if_pos rfl]
      congr 1
      exact sum_congr rfl fun u hu => if_neg (mem_erase.mp hu).1
    rw [e]
    linarith
  · simp only [fill,if_neg ji]
    exact hc j (fun e => hj (mem_erase.mpr ⟨ji,e⟩))

end
end Astra.Finite
