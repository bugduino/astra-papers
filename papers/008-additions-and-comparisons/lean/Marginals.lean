import Counting
namespace Astra
noncomputable section
open Classical Finset
variable {I J X L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype L]
  [DecidableEq I] [DecidableEq J]

lemma marginal (p : I → J) (hp : Function.Injective p) (A : Finset (I → X)) :
    (univ.filter fun z : J → X => z ∘ p ∈ A).card * Fintype.card (I → X) ≤
      A.card * Fintype.card (J → X) := by
  let B := univ.filter fun z : J → X => z ∘ p ∈ A
  let fill := fun (z : J → X) (x : I → X) j =>
    if h : ∃ i, p i = j then x h.choose else z j
  have he (z : J → X) (x : I → X) (i : I) : fill z x (p i) = x i := by
    have hh : ∃ j, p j = p i := ⟨i,rfl⟩
    unfold fill
    rw [dif_pos hh,hp hh.choose_spec]
  let f : B × (I → X) → A × (J → X) :=
    fun a => (⟨a.1.val ∘ p,(mem_filter.mp a.1.property).2⟩,fill a.1.val a.2)
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ hh
    have h1 : x.val ∘ p = y.val ∘ p := congrArg (fun u => u.1.val) hh
    have h2 : fill x.val a = fill y.val b := congrArg Prod.snd hh
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases h : ∃ i, p i = j
      · obtain ⟨i,rfl⟩ := h
        exact congrFun h1 i
      · simpa only [fill,dif_neg h] using congrFun h2 j
    · funext i
      simpa only [he] using congrFun h2 (p i)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem simultaneous [Nonempty X] (p : L → I → J) (hp : ∀ l, Function.Injective (p l))
    (A : Finset (I → X)) (ha : Fintype.card L * A.card < Fintype.card (I → X)) :
    ∃ z : J → X, ∀ l, z ∘ p l ∉ A := by
  let B (l : L) := univ.filter fun z : J → X => z ∘ p l ∈ A
  let U := univ.biUnion B
  have hu : U.card * Fintype.card (I → X) ≤
      Fintype.card L * (A.card * Fintype.card (J → X)) := by
    refine (Nat.mul_le_mul_right _ (card_biUnion_le (s:=univ) (t:=B))).trans ?_
    rw [sum_mul]
    simpa only [card_univ,smul_eq_mul] using sum_le_card_nsmul univ
      (fun l => (B l).card * Fintype.card (I → X)) _ (fun l _ => marginal _ (hp l) A)
  by_contra! h
  have he : U = univ := eq_univ_of_forall (fun z => by
    obtain ⟨l,hl⟩ := h z
    exact mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨mem_univ _,hl⟩⟩)
  rw [he,card_univ,mul_comm,← mul_assoc] at hu
  exact not_lt_of_ge hu (Nat.mul_lt_mul_of_pos_right ha Fintype.card_pos)

#print axioms simultaneous
end
end Astra
