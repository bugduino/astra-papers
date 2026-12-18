import Refine
import Readings
namespace Astra
noncomputable section
open Classical Finset
variable {I A : Type} [Fintype I] [Fintype A] {q d w : ℕ}

def truncate (w a : ℕ) : Fin (2^w) := ⟨a % (2^w),Nat.mod_lt _ (by positivity)⟩

def counters (D : A → V I) (f : (I → Bool) → A → ℕ)
    (bound : ∀ x a, f x a < 2^w)
    (exactVal : ∀ x a, (f x a : ℝ) = form (word x) (D a)) :
    Reading I (Set.range D) (Fintype.card A * w) where
  Out := A → Fin (2^w)
  inhabited := ⟨fun _ => truncate w 0⟩
  code x a := truncate w (f x a)
  size := by rw [Fintype.card_fun,Fintype.card_fin,mul_comm,pow_mul]
  agrees := by
    rintro x y h _ ⟨a,rfl⟩
    rw [← exactVal,← exactVal]
    have he := congrArg Fin.val (congrFun h a)
    simp only [truncate,Nat.mod_eq_of_lt (bound _ _)] at he
    rw [he]

def hashRow (y : I → Fin 4 → Fin q) (a : Fin 4 × Fin q) : V I :=
  fun i => if y i a.1 = a.2 then 1 else 0

def binTotal (y : I → Fin 4 → Fin q) (x : I → Bool) (a : Fin 4 × Fin q) : ℕ :=
  (univ.filter fun i => y i a.1 = a.2 ∧ x i = true).card

lemma bin_value (y : I → Fin 4 → Fin q) (x : I → Bool) (a : Fin 4 × Fin q) :
    (binTotal y x a : ℝ) = form (word x) (hashRow y a) := by
  simp only [binTotal,card_filter,Nat.cast_sum,form]
  apply sum_congr rfl
  intro i _
  by_cases h : y i a.1 = a.2 <;> simp [hashRow,h,word]

def hash_reading (y : I → Fin 4 → Fin q)
    (cap : ∀ a l, (univ.filter fun i => y i a = l).card ≤ 256) :
    Reading I (Set.range (hashRow y)) (Fintype.card (Fin 4 × Fin q) * 9) :=
  counters _ (binTotal y) (by
    intro x a
    refine lt_of_le_of_lt (b:=(univ.filter fun i => y i a.1 = a.2).card) ?_ ((cap a.1 a.2).trans_lt (by decide))
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩) (bin_value y)

lemma hash_distance {y : I → Fin 4 → Fin q} (sep : Separates y d) :
    Distance (Set.range (hashRow y)) d := by
  intro z hz hn
  let S := univ.filter fun i => z i ≠ 0
  have hp : 0 < S.card := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  by_contra! hd
  obtain ⟨a,l,h⟩ := sep S hp hd.le
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have hf := mem_filter.mp (show i ∈ S.filter (fun j => y j a = l) by rw [hi]; simp)
  have he := hz _ ⟨(a,l),rfl⟩
  unfold form at he
  rw [sum_eq_single i] at he
  · exact (mem_filter.mp hf.1).2 (by simpa [hashRow,hf.2] using he)
  · intro j _ hj
    by_cases h1 : z j = 0
    · simp [h1]
    have h2 : y j a ≠ l := fun hv => hj (mem_singleton.mp
      (hi ▸ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,hv⟩ :
        j ∈ S.filter (fun b => y b a = l))))
    simp [hashRow,h2]
  · simp

#print axioms hash_reading
#print axioms hash_distance
end
end Astra
