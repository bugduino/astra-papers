import LightBins
import Models
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I Q B : Type} [Fintype I] [Fintype Q] [Fintype B] {h t q : ℕ}

theorem Expands.finer {y : Stubs I → Q} (exp : Expands y h)
    {g : Stubs I → B} (refines : ∀ i j, g i = g j → y i = y j) :
    Expands g h := by
  intro E ne small
  have he : ((edges E).image y).card ≤ ((edges E).image g).card := by
    by_cases empty : IsEmpty Q
    · obtain ⟨i,_⟩ := ne
      exact (empty.false (y (i,0))).elim
    haveI : Nonempty Q := not_isEmpty_iff.mp empty
    let r (b : B) : Q := if e : ∃ i, g i = b then y e.choose else Classical.arbitrary Q
    have er (i) : r (g i) = y i := by
      have ex : ∃ t, g t = g i := ⟨i,rfl⟩
      rw [show r (g i) = y ex.choose by simp [r,ex]]
      exact refines _ _ ex.choose_spec
    have eq : r ∘ g = y := funext er
    have hh := card_image_le (s:=(edges E).image g) (f:=r)
    rwa [image_image,eq] at hh
  exact lt_of_lt_of_le (exp E ne small) he

theorem groups_exist (I : Type) [Fintype I] (ht : 0 < t)
    (enough : 6*h ≤ t) (bound : 2^22*Fintype.card I*h ≤ t^2)
    (space : t + Fintype.card I * 8 / 16384 ≤ q) :
    ∃ G : Groups I (Fin q), Peel G 8 5 h ∧ ∀ i, (G i).card ≤ 16384 := by
  letI : NeZero t := ⟨ht.ne'⟩
  obtain ⟨y,e⟩ := hash_exists I (Fin t) (h:=h) (by simpa) (by simpa)
  obtain ⟨g,f,c⟩ := split_bins (q:=q) y (by simpa [Stubs] using space)
  refine ⟨bins g,(e.finer f).peel,fun i => card_image_le.trans ?_⟩
  convert c i using 2; ext; simp

def groupRow (G : Groups I Q) (j : Q) : V I := fun i => if i ∈ G j then 1 else 0
def sumBits (G : Groups I Q) (y : I → Bool) (j : Q) :=
  ((G j).filter fun i => y i).card

lemma group_form (G : Groups I Q) (x : V I) (j) :
    form x (groupRow G j) = ∑ i ∈ G j, x i := by
  simp [form,groupRow,mul_ite,← sum_filter]

lemma group_total (G : Groups I Q) (y : I → Bool) (j) :
    form (word y) (groupRow G j) = sumBits G y j := by
  rw [group_form,sumBits]
  simp only [word,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

lemma group_integer (G : Groups I Q) (j) : Integral (groupRow G j) := by
  intro i
  exact ⟨if i ∈ G j then 1 else 0,by simp [groupRow]⟩

#print axioms groups_exist
end
end Astra.Finite
