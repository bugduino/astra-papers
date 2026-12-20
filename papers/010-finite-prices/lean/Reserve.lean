import Repairs
namespace Astra.Finite
noncomputable section
open Classical Finset Submodule Module
variable {I Q : Type} [Fintype I] [Fintype Q] {z a b h : ℕ}
    {G : Groups I Q} {E : Finset I} {i : I} {B : Raw I z} {W : Space I}

lemma recover_width (B : Raw I z) (i : I) (S : Finset I) :
    width (fill B i S) i ≤ charge B S := by
  let A (u : I) := univ.filter fun j => B j u ≠ 0
  refine le_trans (b:=(S.biUnion A).card) (card_le_card ?_) card_biUnion_le
  intro j hj
  by_contra e
  have he (u) (hu : u ∈ S) : B j u = 0 := by
    by_contra ne
    exact e (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
  exact (mem_filter.mp hj).2 (by simp [fill,sum_eq_zero he])

lemma new_charge (B : Raw I z) (i : I) (S t : Finset I) :
    charge (fill B i S) t ≤ charge B t + if i ∈ t then charge B S else 0 := by
  have e : (if i ∈ t then charge B S else 0) = ∑ j ∈ t, if j = i then charge B S else 0 :=
    by simp
  rw [e,charge,charge,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases ji : j = i
  · subst j
    rw [if_pos rfl]
    exact (recover_width _ _ _).trans (Nat.le_add_left _ _)
  · simp [width,fill,ji]

def onlyAt (G : Groups I Q) (E : Finset I) (i : I) :=
  univ.filter fun q => G q ∩ E = {i}

lemma only_split (G : Groups I Q) (E : Finset I) (i : I) :
    Hits G E = Hits G (E.erase i) ∪ onlyAt G E i ∧
    Disjoint (Hits G (E.erase i)) (onlyAt G E i) := by
  have e (q) : G q ∩ E.erase i = (G q ∩ E).erase i := by ext; simp; tauto
  constructor
  · ext q
    simp only [Hits,onlyAt,mem_union,mem_filter,mem_univ,true_and,e]
    constructor
    · intro t
      by_cases h : ((G q ∩ E).erase i).Nonempty
      · exact .inl h
      · right
        obtain ⟨x,hx⟩ := t
        have hi (y) (hy : y ∈ G q ∩ E) : y = i :=
          by_contra fun ne => h ⟨y,mem_erase.mpr ⟨ne,hy⟩⟩
        ext u
        rw [mem_singleton]
        exact ⟨hi _,fun u' => by rw [u',← hi x hx]; exact hx⟩
    · rintro (⟨j,hj⟩|he)
      · exact ⟨j,(mem_erase.mp hj).2⟩
      · simp [he]
  · apply disjoint_left.mpr
    intro q h r
    have mem := (mem_filter.mp h).2
    rw [e,(mem_filter.mp r).2] at mem
    simp at mem

lemma reserve_step (p : Peel G a b h) (hb : a < 2*b)
    (many : b ≤ (onlyAt G E i).card) {q : Q}
    (least : ∀ t ∈ onlyAt G E i, charge B (G q) ≤ charge B (G t)) :
    let C := fill B i (G q)
    (2*b-a)*density C + reserve G C (E.erase i) ≤
    (2*b-a)*density B + reserve G B E := by
  let U := Hits G (E.erase i)
  let A := onlyAt G E i
  let R := U.filter fun t => i ∈ G t
  let C := fill B i (G q)
  let v := charge B (G q)
  obtain ⟨eq,ds⟩ := only_split G E i
  have du : R.card + A.card ≤ a := by
    have ds2 : Disjoint R A := ds.mono_left (filter_subset _ _)
    rw [← card_union_of_disjoint ds2]
    refine (card_le_card ?_).trans (p.load i)
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp ht with hv|hv
    · exact (mem_filter.mp hv).2
    · have he := (mem_filter.mp hv).2
      exact (mem_inter.mp (show i ∈ G t ∩ E by simp [he])).1
  have mn : A.card * v ≤ ∑ t ∈ A, charge B (G t) :=
    by simpa [v] using sum_le_sum (s:=A) least
  have more : reserve G C (E.erase i) ≤ (∑ t ∈ U, charge B (G t)) + R.card*v := by
    have up := sum_le_sum (s:=U) fun t _ => new_charge B i (G q) (G t)
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at up
    exact up
  have dc : density C ≤ density B + v := by simpa [v] using new_charge B i (G q) univ
  have le : 2*b-a+R.card ≤ A.card := by change b ≤ A.card at many; omega
  have pay := (Nat.mul_le_mul_right v le).trans mn
  have eq2 : reserve G B E = (∑ t ∈ U, charge B (G t)) + ∑ t ∈ A, charge B (G t) := by
    unfold reserve
    rw [eq,sum_union ds]
  have budget := Nat.mul_le_mul_left (2*b-a) dc
  rw [mul_add] at budget
  rw [add_mul] at pay
  change (2*b-a)*density C + reserve G C (E.erase i) ≤ _
  omega

end
end Astra.Finite
