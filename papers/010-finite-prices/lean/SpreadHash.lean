import Refine
import RepairRank
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I Q : Type} [Fintype I] [Fintype Q] {s h m q : ℕ}

lemma sparse_bad (hs : 0 < s) (bound : 2^22*m*s ≤ q^2) :
    4^s * (m.choose s * q.choose (6*s) * (6*s)^(8*s)) ≤ q^(8*s) := by
  apply le_of_mul_le_mul_right _ (show 0 < s^s by positivity)
  have he : 4*(4*m)*(4*q)^6*(6*s)^2 ≤ q^8*s := by
    calc
      _ = 2359296*m*s*q^6*s := by ring
      _ ≤ q^2*q^6*s := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m
          (by decide : 2359296 ≤ 2^22))).trans bound
      _ = _ := by ring
  calc
    _ = 4^s * (m.choose s * s^s) * (q.choose (6*s) * (6*s)^(6*s)) * (6*s)^(2*s) := by
      conv_lhs => rw [show 8*s=6*s+2*s by omega,pow_add]
      ring
    _ ≤ 4^s*(4*m)^s*(4*q)^(6*s)*(6*s)^(2*s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cheap_choose m s))
        (cheap_choose q (6*s)))
    _ = (4*(4*m)*(4*q)^6*(6*s)^2)^s := by rw [pow_mul,pow_mul]; simp only [mul_pow]
    _ ≤ _ := by rw [pow_mul,← mul_pow]; exact Nat.pow_le_pow_left he _

abbrev Stubs (I : Type) := I × Fin 8
def edges (E : Finset I) : Finset (Stubs I) := E ×ˢ univ
def crowded (I Q : Type) [Fintype I] [Fintype Q] (s : ℕ) :=
  (univ : Finset (subsetsOf I s × subsetsOf Q (6*s))).biUnion fun p =>
    allIn (edges p.1.val) p.2.val

lemma crowded_bound [Nonempty Q] (hs : 0 < s) (bound : 2^22*Fintype.card I*s ≤ Fintype.card Q^2) :
    4^s * (crowded I Q s).card ≤ Fintype.card (Stubs I → Q) := by
  let A := subsetsOf I s × subsetsOf Q (6*s)
  let Y := Stubs I → Q
  let C (a : A) := allIn (edges a.1.val) a.2.val
  let t := Fintype.card Q
  have hc (a : A) : (C a).card*t^(8*s) ≤ (6*s)^(8*s)*Fintype.card Y := by
    have e := box_count (edges a.1.val) a.2.val
    rw [show (edges a.1.val).card = 8*s by
      simp [edges,(mem_powersetCard.mp a.1.property).2,Nat.mul_comm],
      (mem_powersetCard.mp a.2.property).2] at e
    exact e
  have all : (crowded I Q s).card*t^(8*s) ≤ Fintype.card A * ((6*s)^(8*s)*Fintype.card Y) := by
    refine (Nat.mul_le_mul_right _ (card_biUnion_le (s:=univ) (t:=C))).trans ?_
    rw [sum_mul]
    simpa using sum_le_card_nsmul univ (fun a => (C a).card*t^(8*s)) _ (fun a _ => hc a)
  have num : Fintype.card A = (Fintype.card I).choose s * t.choose (6*s) := by
    simp [A,subsetsOf,card_powersetCard,t]
  have up := sparse_bad hs bound
  rw [← num] at up
  have ht : 0 < t := Fintype.card_pos
  apply le_of_mul_le_mul_right _ (show 0 < t^(8*s) by positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ all).trans ?_
  rw [← mul_assoc (Fintype.card A),← mul_assoc,mul_comm (Fintype.card Y)]
  exact Nat.mul_le_mul_right _ up

def Expands (y : Stubs I → Q) (h : ℕ) :=
  ∀ E : Finset I, E.Nonempty → E.card ≤ h → 6*E.card < ((edges E).image y).card

theorem hash_exists (I Q : Type) [Fintype I] [Fintype Q] [Nonempty Q]
    (enough : 6*h ≤ Fintype.card Q) (bound : 2^22*Fintype.card I*h ≤ Fintype.card Q^2) :
    ∃ y : Stubs I → Q, Expands y h := by
  let U := (range h).biUnion fun s => crowded I Q (s+1)
  have he : U.card < Fintype.card (Stubs I → Q) := by
    refine card_biUnion_le.trans_lt (sum_tiny _ Fintype.card_pos h ?_)
    intro s hs
    exact crowded_bound (by omega)
      ((Nat.mul_le_mul_left _ (show s+1 ≤ h by omega)).trans bound)
  have hn : ∃ y, y ∉ U := by
    by_contra! h
    rw [eq_univ_of_forall h,card_univ] at he
    exact lt_irrefl _ he
  obtain ⟨y,hy⟩ := hn
  refine ⟨y,fun E ne small => ?_⟩
  by_contra! crowded'
  obtain ⟨T,ht,hu,hc⟩ := exists_subsuperset_card_eq (subset_univ ((edges E).image y))
    crowded' (by rw [card_univ]; omega)
  have hp := card_pos.mpr ne
  apply hy
  refine mem_biUnion.mpr ⟨E.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp]
  exact mem_biUnion.mpr ⟨(⟨E,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    ⟨T,mem_powersetCard.mpr ⟨hu,hc⟩⟩),mem_univ _,mem_filter.mpr
      ⟨mem_univ _,fun i hi => ht (mem_image_of_mem y hi)⟩⟩

end
end Astra.Finite
