import FragProjection

/-! The disjoint-copy argument for hitting a subprobability, Section 5. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {π : X → ℝ}
  {row : X → Finset V} {q R t : ℝ} {m j : ℕ}

def embed (i : Fin m) : V ↪ Fin m × V := ⟨fun v => (i,v),fun _ _ h => congrArg Prod.snd h⟩

def copies (m : ℕ) (row : X → Finset V) (x : Fin m × X) := (row x.2).map (embed x.1)

def copyLaw (m : ℕ) (π : X → ℝ) (t : ℝ) (x : Fin m × X) := π x.2 / (m*t)

omit [Fintype V] [DecidableEq V] [Fintype X] in
lemma copy_mem (a : Fin m × X) (v : Fin m × V) :
    v ∈ copies m row a ↔ a.1 = v.1 ∧ v.2 ∈ row a.2 := by
  rcases a with ⟨i,x⟩
  rcases v with ⟨k,y⟩
  simp [copies,embed,and_comm]

lemma copy_mass (ht : 0 < t) (hm : 1 ≤ m*t) (he : ∑ i, π i = t) :
    (∑ a, copyLaw m π t a) = 1 := by
  have hm' : (0:ℝ) < m := pos_of_mul_pos_left (zero_lt_one.trans_le hm) ht.le
  rw [Fintype.sum_prod_type]
  simp only [copyLaw,← sum_div,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit [Fintype V] in
lemma copy_cap (h : Cap R π row) (hR : 0 < R) (ht : 0 < t)
    (hm : 1 ≤ m*t) (he : ∑ i, π i = t) : Cap R (copyLaw m π t) (copies m row) := by
  have hmt := zero_lt_one.trans_le hm
  have hn : ∀ a, 0 ≤ copyLaw m π t a := fun a => div_nonneg (h.nn _) hmt.le
  refine cap_of_mass hn fun T => ?_
  by_cases hT : T = ∅
  · simpa [mass,hT] using (copy_mass ht hm he).le
  by_cases hp : 0 < mass (copyLaw m π t) (fun a => T ⊆ copies m row a)
  · obtain ⟨a,_,ha⟩ := mass_pos hp
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hT
    let F := T.image Prod.snd
    have hu : F.card = T.card := by
      refine card_image_iff.mpr fun x hx y hy he => Prod.ext ?_ he
      exact ((copy_mem a x |>.mp (ha hx)).1.symm.trans ((copy_mem a y).mp (ha hy)).1)
    have hsub : mass (copyLaw m π t) (fun a => T ⊆ copies m row a) ≤
        mass (copyLaw m π t) (fun b => b.1 = v.1 ∧ F ⊆ row b.2) := by
      refine mass_subset hn fun b _ hb => ⟨((copy_mem b v).mp (hb hv)).1,?_⟩
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact ((copy_mem b u).mp (hb hu)).2
    refine hsub.trans ?_
    have heq : mass (copyLaw m π t) (fun b => b.1 = v.1 ∧ F ⊆ row b.2) =
        mass π (fun i => F ⊆ row i) / (m*t) := by
      unfold mass
      rw [Fintype.sum_prod_type,sum_comm,sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single v.1]
      · by_cases hf : F ⊆ row x <;> simp [hf,copyLaw]
      · intro i _ hi
        simp [hi]
      · simp
    rw [heq, ← hu]
    exact (div_le_self (mass_nn h.nn _) hm).trans (cap_mass h _)
  · exact (le_of_not_gt hp).trans (by positivity)

omit [DecidableEq V] [Fintype X] in
lemma hit_mass (q : ℝ) (row : X → Finset V) (π : X → ℝ) :
    mass (ber q) (Hit row π) = 1 - fail q (Hit row π) := by
  classical
  rw [fail_mass,mass_neg,ber_sum,sub_sub_cancel]

/-- A subprobability need not be scaled to spread tR. Instead use copies
to preserve R and obtain a success probability at least t/4. -/
theorem hit_subprobability (h : Cap R π row) (ht : 0 < t) (he : ∑ i, π i = t)
    (hj : ∀ x, 0 < π x → (row x).card ≤ j)
    (hR : 0 < R) (hq : (rounds j : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1) :
    t/4 ≤ mass (ber q) (Hit row π) := by
  have hp : 0 < q := pos_of_mul_pos_left
    (lt_of_lt_of_le (by unfold rounds; positivity) hq) hR.le
  let m := ⌈1/t⌉₊
  have hm : 1 ≤ m*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hc : (m:ℝ)*t ≤ 2 := by
    have h' : (m:ℝ) < 1/t + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 := mul_le_mul_of_nonneg_right h'.le ht.le
    rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at h1
    linarith [h.mass]
  have hπ (a : Fin m × X) (ha : 0 < copyLaw m π t a) : 0 < π a.2 :=
    (h.nn _).lt_of_ne (by intro h0; simp [copyLaw,← h0] at ha)
  have hhit := hit (copy_cap h hR ht hm he) (copy_mass ht hm he)
    (fun a ha => by simpa [copies] using hj _ (hπ a ha)) hR hq hq1
  let P (i : Fin m) (W : Finset (Fin m × V)) := Hit row π (proj (embed i) W)
  have hupper := mass_cover (P := Hit (copies m row) (copyLaw m π t)) (ber_nn hp.le hq1)
    univ P (by
      rintro W _ ⟨a,ha,hs⟩
      exact ⟨a.1,mem_univ _,a.2,hπ a ha,(map_subset_proj _ _ _).mp hs⟩)
  have hproj (i : Fin m) : mass (ber q) (P i) = mass (ber q) (Hit row π) := by
    exact (push_event (ber q) (proj (embed i)) (Hit row π)).symm.trans
      (congrArg (fun w => mass w (Hit row π)) (project_ber hp (embed i)))
  simp only [hproj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hupper
  rw [hit_mass] at hupper
  have hn := mass_nn (ber_nn hp.le hq1) (Hit row π)
  nlinarith [mul_le_mul_of_nonneg_right hc hn, mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2 ≤ m * mass (ber q) (Hit row π) by linarith) ht.le]

end Frag
