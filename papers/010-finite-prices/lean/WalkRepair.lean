import Fibers16
import HeadCount

namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset Astra.Walk
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
variable {h h₀ : ℕ} (H : Groups (Fin 9 → P) Q) (G : Net I P)

def allGroups : Groups (Path I P 9) (Fin (9+1) × (I × Q)) :=
  fun k => cell H (stage G 9 k.1) k.2.1 k.2.2
lemma max_load (hl : ∀ p, occ H p ≤ 16) (x : Path I P 9) :
    occ (allGroups H G) x ≤ 160 := by
  have aux {A B C : Type} [Fintype B] [Fintype C] (U : Groups A (B × C)) (v : A) :
      occ U v = ∑ j : B, occ (fun t => U (j,t)) v := by
    simp only [occ,card_filter,Fintype.sum_prod_type]
  rw [aux]
  have e (j : Fin (9+1)) (_ : j ∈ (univ : Finset (Fin (9+1)))) :
      occ (fun t : I × Q => allGroups H G (j,t)) x ≤ 16 := cell_load H (stage G 9 j) hl x
  simpa using sum_le_sum e

lemma score (S : Finset (Path I P 9))
    (hl : Local H h₀) (hsize : Fintype.card (Fin 9 → P) ≤ 2^62*h₀) (j : Fin (9+1)) :
    12*S.card ≤ (∑ x ∈ S, solos (fun q : I × Q => allGroups H G (j,q)) S x) +
      12*∑ i, if i ∈ heavy G S j then (block G S j i).card else 0 := by
  have e (i : I) (hi : i ∈ (univ : Finset I)) :
      12*(block G S j i).card ≤ (∑ p ∈ block G S j i, solos H (block G S j i) p) +
      12*(if i ∈ heavy G S j then (block G S j i).card else 0) := by
    split
    · omega
    · rename_i hn
      have hh : ¬ Fintype.card (Fin 9 → P) < 2^62*(block G S j i).card :=
        fun he => hn (mem_filter.mpr ⟨hi,he⟩)
      simpa using hl (block G S j i) (by omega)
  have he := sum_le_sum e
  rw [← mul_sum,mass_total,sum_add_distrib,← mul_sum] at he
  exact he.trans (Nat.add_le_add_right (score_layer H (stage G 9 j) S) _)

lemma merge (S : Finset (Path I P 9)) :
    ∑ j : Fin (9+1), ∑ x ∈ S, solos (fun q : I × Q => allGroups H G (j,q)) S x =
      ∑ x ∈ S, solos (allGroups H G) S x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [solos,card_filter,Fintype.sum_prod_type]

variable [Nonempty I] [Nonempty P]
theorem peel_walk (hl : Local H h₀) (hsize : Fintype.card (Fin 9 → P) ≤ 2^62*h₀)
    (load : ∀ p, occ H p ≤ 16)
    (mix : Gap G (1/2^80)) (hh : 2^134*h ≤ Fintype.card (Path I P 9)) :
    Peel (allGroups H G) 160 100 h := by
  refine ⟨max_load H G load,fun S ne small => ?_⟩
  have sc := sum_le_sum (s:=univ) (fun j _ => score H G S hl hsize j)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,merge,← mul_sum] at sc
  have he := light_visits mix S ((Nat.mul_le_mul_left _ small).trans hh)
  by_contra! hx
  have weak : ∑ i ∈ S, solos (allGroups H G) S i ≤ S.card*99 := by
    simpa using sum_le_sum (s:=S) (f:=fun i => solos (allGroups H G) S i)
      (g:=fun _ => 99) fun i hi => Nat.le_of_lt_succ (hx i hi)
  have := card_pos.mpr ne
  omega

#print axioms peel_walk
end
end Astra.Finite.Fixed
