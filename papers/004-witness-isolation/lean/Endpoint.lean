import Sizes
namespace Iso
noncomputable section

/-- Conversion of the existential machine statement to independent
choices for each list of regions. -/
theorem obtain_machines {P J : Type} [Fintype P] [Fintype J] [DecidableEq J]
    (k n₀ L : ℕ) (h : V P × V J → Bool) (C : ℝ) (p : ℕ → ℕ)
    (hk : 10 ≤ k) (ha : Fintype.card P ≤ L) (hd : Fintype.card J ≤ L)
    (hh : Sig (reads P J) L h)
    (iso : ∀ (A I : Type) [Fintype A] [Fintype I] [DecidableEq I] (B : ℕ)
      (g : V A × V I → Bool), Fintype.card A ≤ B → Fintype.card I ≤ B →
      n₀ ≤ Fintype.card I → Sig (reads A I) B g →
      ∃ (s r : ℕ) (a : V A × V (Fin s) → Fin r → Row I),
        s ≤ p B ∧ r ≤ p B ∧ Net (reads A (Fin s)) (p B) (outputBank a) ∧
        ∀ x, (∃ z, solution g x z) → Flat (solution g x) →
          C / Fintype.card I ≤ (D.avg (V (Fin s))).E
            (fun u => bit (∃! z, solution g x z ∧ accepts (a (x,u)) z))) :
    Nonempty (Machines h (Fin (ambient k n₀ L)) (batch k n₀ L) (depth k n₀ L)
      (p (size k n₀ L)) C) := by
  let I := Fin (ambient k n₀ L)
  let A := Fin (batch k n₀ L) × P
  have ha' : Fintype.card A ≤ size k n₀ L := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ ha).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hd' : Fintype.card (I ⊕ J) ≤ size k n₀ L := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact (Nat.add_le_add_left hd _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hmin : n₀ ≤ Fintype.card (I ⊕ J) := by
    rw [Fintype.card_sum,Fintype.card_fin]
    have hn := Nat.le_mul_of_pos_left (3*k+L+n₀+1) (show 0<k by omega)
    unfold ambient width; omega
  apply Classical.nonempty_pi.mpr
  intro R
  have hg := merge_net h R hh
  rw [Fintype.card_fin] at hg
  obtain ⟨s,r,a,hs,hr,hnet,hgood⟩ :=
    iso A (I ⊕ J) (size k n₀ L) _ ha' hd' hmin (hg.allow (Nat.le_add_left _ _))
  exact ⟨s,r,a,hs,hr,hnet,hgood⟩

theorem promise_one {P J : Type} [Fintype P] [Fintype J] [DecidableEq J]
    (k n₀ L b : ℕ) (h : V P × V J → Bool) (C : ℝ)
    (hk : 10 ≤ k) (hc : 1+10/(k:ℝ) ≤ C)
    (ha : Fintype.card P ≤ L) (hd : Fintype.card J ≤ L)
    (M : Machines h (Fin (ambient k n₀ L)) (batch k n₀ L) (depth k n₀ L) b C) :
    ∃ f : V P → Bool, Sig (ports id)
      (countCost (rounds k n₀ L) (localCost (arity k n₀ L) b (depth k n₀ L) L)) f ∧
      Separates h f := by
  let t := width k n₀ L
  let I := Fin (ambient k n₀ L)
  let n := Fintype.card (I ⊕ J)
  let N := arity k n₀ L
  let K := testScale k t N
  have hk' : 0 < k := by omega
  have ht : 0 < t := by unfold t width; positivity
  haveI : NeZero t := ⟨ht.ne'⟩
  have hK : 0 < K := by unfold K testScale samples; positivity
  have he : n = 3*k+t+Fintype.card J := by
    unfold n I; rw [Fintype.card_sum,Fintype.card_fin]; rfl
  have hn : n ≤ N := by rw [he]; exact Nat.add_le_add_left hd _
  have hn' : 0 < n := by omega
  have hn₂ : n*k ≤ t*(k+1) := by
    rw [he]
    unfold t width
    nlinarith [Nat.mul_le_mul_right k hd]
  have hc' : 0 ≤ C := le_trans (by positivity) hc
  have hgap := gap_ok hk ht hn' hn₂ hn hc
  obtain ⟨hτ,hτ'⟩ := inverse_scale _ (Nat.mul_pos hk' ht)
  obtain ⟨hη,hη'⟩ := inverse_scale _ hK
  have hrep : ((Fintype.card P+Fintype.card P:ℕ):ℝ) < rounds k n₀ L * ((1:ℝ)/K)^2 := by
    exact lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add ha ha) (repeat_bound (L+L) K hK)
  have heq : 3*k+t ≤ Fintype.card I := by rw [Fintype.card_fin]; exact le_rfl
  have hw := weak_tests h hk' heq M hτ hτ' hη hc' hgap
  obtain ⟨a,hsmall,hgood⟩ := learn h hη hη' hrep hw
  have hcost := local_mono (b:=b) (l:=depth k n₀ L) hn hd
  refine ⟨a,hsmall.allow ?_,hgood⟩
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add hcost hcost) _)

theorem constant_slack {C : ℝ} (hc : 1 < C) :
    ∃ k : ℕ, 10 ≤ k ∧ 1+10/(k:ℝ) ≤ C := by
  obtain ⟨j,hj⟩ := exists_nat_gt (10 / (C-1))
  refine ⟨j+10,by omega,?_⟩
  have h : 10 / (C-1) ≤ ((j+10:ℕ):ℝ) := by push_cast; linarith
  rw [div_le_iff₀ (by linarith)] at h
  have hu : 10/((j+10:ℕ):ℝ) ≤ C-1 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem endpoint : Endpoint := by
  intro C hc
  rintro ⟨p,n₀,hp,iso⟩
  obtain ⟨k,hk,hslack⟩ := constant_slack hc
  apply fromUnique
  refine ⟨overhead p k n₀,poly_overhead hp k n₀,?_⟩
  intro P J _ _ _ L h ha hd hh
  obtain ⟨M⟩ := obtain_machines k n₀ L h C p hk ha hd hh iso
  exact promise_one k n₀ L _ h C hk hslack ha hd M
end
end Iso
#print axioms Iso.endpoint
