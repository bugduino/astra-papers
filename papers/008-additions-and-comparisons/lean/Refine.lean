import Hash
namespace Astra
noncomputable section
open Classical Finset
variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq B] {q d : ℕ}

lemma split_bins (f : I → B) (hq : Fintype.card B + Fintype.card I / 256 ≤ q) :
    ∃ g : I → Fin q, (∀ i j, g i = g j → f i = f j) ∧
      ∀ l, (univ.filter fun i => g i = l).card ≤ 256 := by
  let S := fun b => univ.filter fun i => f i = b
  let m := fun b => (S b).card / 256 + 1
  have hc : Fintype.card ((b : B) × Fin (m b)) ≤ q := by
    have he : Fintype.card I = ∑ b, (S b).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
    have h1 : (∑ b, (S b).card / 256) * 256 ≤ Fintype.card I := by
      rw [he,sum_mul]
      exact sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)
    simp only [Fintype.card_sigma,Fintype.card_fin,m,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    omega
  let e := Fintype.equivFin ((b : B) × Fin (m b))
  let pack : ((b : B) × Fin (m b)) → Fin q := fun a => Fin.castLE hc (e a)
  have hi : Function.Injective pack := by
    intro x y he
    exact e.injective (Fin.ext (congrArg (fun z : Fin q => z.val) he))
  let rank := fun b => Fintype.equivFin (S b)
  let r (i : I) := (rank (f i) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).val
  have hr (i : I) : r i < (S (f i)).card := by
    simpa only [Fintype.card_coe] using (rank (f i) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).isLt
  have ht (i j : I) (h : f i = f j) (he : r i = r j) : i = j := by
    have hj : j ∈ S (f i) := mem_filter.mpr ⟨mem_univ _,h.symm⟩
    have haux (b : B) (h : f j = b) : ∀ p : j ∈ S b, r j = (rank b ⟨j,p⟩).val := by
      subst b
      exact fun _ => rfl
    have ha := haux _ h.symm hj
    rw [ha] at he
    exact congrArg Subtype.val ((rank (f i)).injective
      (show rank (f i) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ = rank (f i) ⟨j,hj⟩ from Fin.ext he))
  let p (i : I) : ((b : B) × Fin (m b)) :=
    ⟨f i,⟨r i / 256,by unfold m; have := hr i; omega⟩⟩
  let g := pack ∘ p
  have hf (i j) (h : g i = g j) : f i = f j := congrArg Sigma.fst (hi h)
  refine ⟨g,hf,fun l => ?_⟩
  let T := univ.filter fun i => g i = l
  let rem' : T → Fin 256 := fun i => ⟨r i.val % 256,Nat.mod_lt _ (by decide)⟩
  have hinj : Function.Injective rem' := by
    intro i j hh
    have he := (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
    have hv : r i.val / 256 = r j.val / 256 :=
      congrArg (fun z : (b : B) × Fin (m b) => z.2.val) (hi he)
    have hrem : r i.val % 256 = r j.val % 256 := congrArg Fin.val hh
    exact Subtype.ext (ht _ _ (hf _ _ he) (by omega))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective rem' hinj

theorem hash_header (I B : Type) [Fintype I] [Fintype B] [Nonempty B]
    [DecidableEq I] [DecidableEq B] (hb : d ≤ Fintype.card B)
    (hs : 256 * Fintype.card I * d ≤ Fintype.card B ^ 2)
    (hq : Fintype.card B + Fintype.card I / 256 ≤ q) :
    ∃ y : I → Fin 4 → Fin q, Separates y d ∧
      ∀ a l, (univ.filter fun i => y i a = l).card ≤ 256 := by
  obtain ⟨x,hx⟩ := separating_hashes I B hb hs
  choose g hf hc using fun a => split_bins (fun i => x i a) hq
  refine ⟨fun i a => g a i,?_,hc⟩
  intro S hp hd
  obtain ⟨a,l,h⟩ := hx S hp hd
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have hm := mem_filter.mp (show i ∈ S.filter (fun j => x j a = l) by rw [hi]; simp)
  refine ⟨a,g a i,card_eq_one.mpr ⟨i,?_⟩⟩
  ext j
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hj,he⟩
    exact mem_singleton.mp (hi ▸ (mem_filter.mpr ⟨hj,(hf a _ _ he).trans hm.2⟩ :
      j ∈ S.filter (fun k => x k a = l)))
  · rintro rfl
    exact ⟨hm.1,rfl⟩

#print axioms hash_header
end
end Astra
