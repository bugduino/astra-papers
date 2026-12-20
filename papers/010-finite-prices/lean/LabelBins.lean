import Bins10
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq B] {q d : ℕ}

lemma label_bins {t : ℕ} (ht : 0 < t) (f : I → B) (hq : Fintype.card B + Fintype.card I / t ≤ q) :
    ∃ g : I → Fin q, (∀ i j, g i = g j → f i = f j) ∧
      ∀ l, (univ.filter fun i => g i = l).card ≤ t := by
  let S := fun b => univ.filter fun i => f i = b
  let m := fun b => (S b).card / t + 1
  have hc : Fintype.card ((b : B) × Fin (m b)) ≤ q := by
    have he : Fintype.card I = ∑ b, (S b).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
    have h1 : (∑ b, (S b).card / t) * t ≤ Fintype.card I := by
      rw [he,sum_mul]
      exact sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)
    simp only [Fintype.card_sigma,Fintype.card_fin,m,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    have := (Nat.le_div_iff_mul_le ht).mpr h1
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
  have hte (i j : I) (h : f i = f j) (he : r i = r j) : i = j := by
    have hj : j ∈ S (f i) := mem_filter.mpr ⟨mem_univ _,h.symm⟩
    have haux (b : B) (h : f j = b) : ∀ p : j ∈ S b, r j = (rank b ⟨j,p⟩).val := by
      subst b
      exact fun _ => rfl
    have ha := haux _ h.symm hj
    rw [ha] at he
    exact congrArg Subtype.val ((rank (f i)).injective
      (show rank (f i) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ = rank (f i) ⟨j,hj⟩ from Fin.ext he))
  let p (i : I) : ((b : B) × Fin (m b)) :=
    ⟨f i,⟨r i / t,Nat.lt_succ_of_le (Nat.div_le_div_right (hr i).le)⟩⟩
  let g := pack ∘ p
  have hf (i j) (h : g i = g j) : f i = f j := congrArg Sigma.fst (hi h)
  refine ⟨g,hf,fun l => ?_⟩
  let T := univ.filter fun i => g i = l
  let rem' : T → Fin t := fun i => ⟨r i.val % t,Nat.mod_lt _ ht⟩
  have hinj : Function.Injective rem' := by
    intro i j hh
    have he := (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
    have hv : r i.val / t = r j.val / t :=
      congrArg (fun z : (b : B) × Fin (m b) => z.2.val) (hi he)
    have hrem : r i.val % t = r j.val % t := congrArg Fin.val hh
    exact Subtype.ext (hte _ _ (hf _ _ he) (by rw [← Nat.mod_add_div (r i.val) t,hrem,hv,Nat.mod_add_div]))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective rem' hinj


end
end Astra.Finite
