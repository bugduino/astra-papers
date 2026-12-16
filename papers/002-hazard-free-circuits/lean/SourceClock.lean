import SourceMeter

/-! Quadratic dependence on the source length for a sequential list
implementation. Every instance of a backward reference is counted,
including both signs and repeated arguments of the same gate. -/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public Packing

def visitsBase (n k b : ℕ) :=
  totalScans n k b +
    hashLimit n k * (hashLimit n k * ((2^(k+(k/b+1)) * 2^(48*k)) *
      ((2*k+1)*(rows (blockLimit k b) k b * (2^(2*k)*(2^(2*k)*(2*n+9)))))))

theorem pass_quad (n r : ℕ) : passCost n r ≤ (2*n+9)*(r+1)^2 := by
  calc
    _ ≤ passCost n r + (2*n*r^2 + 5*r^2 + 2*n*r + 10*r + 2*n + 8) :=
      Nat.le_add_right _ _
    _ = _ := by unfold passCost rowPrice; ring

theorem visits_le (n k b r : ℕ) :
    totalVisits n k b r ≤ visitsBase n k b * (r+1)^2 := by
  have H := pass_quad n r
  have le : totalScans n k b ≤ totalScans n k b * (r+1)^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  unfold totalVisits sectionVisits extraPass visitsBase
  rw [add_mul (totalScans n k b)]
  rw [mul_add _ (limit n k b (blockLimit k b)), mul_add (hashLimit n k), mul_add (hashLimit n k)]
  refine Nat.add_le_add le ?_
  simp only [mul_assoc]
  gcongr

theorem visits_small : Packing.Small (fun x => visitsBase x.n x.k (Packing.width x.n)) := by
  have one := number 1
  have two := number 2
  have table := state_size.times ((smallK.add one).power 2)
  have expK (d : ℕ) : Packing.Small (fun x => 2^(d*x.k)) := by
    refine dominated (twoK.power d) (fun x => ?_)
    dsimp only
    rw [← pow_mul,mul_comm d]
  have source := (two.times smallN).add (number 9)
  have pairs := (expK 2).times ((expK 2).times source)
  have levels := ((two.times smallK).add one).times (table.times pairs)
  exact overhead.add
    (hash_size.times (hash_size.times ((profile_size.times (expK 48)).times levels)))

/-- The measured program emits the same numbered instructions. The
clock is for source visits and searches of state, template and address
tables. It leaves out the computation of the templates themselves. -/
theorem source_clock :
    ∃ c : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)),
      (buildSurvey n k hk hn src).1 = emit n k hk hn src ∧
      (buildSurvey n k hk hn src).2 ≤ 2^(c*k)*(n+1)^c*(src.length+1)^2 := by
  obtain ⟨c,h⟩ := visits_small
  refine ⟨c,fun n k hk hn src => ?_⟩
  have cap := h ⟨n,k,src.length,hk,hn⟩
  dsimp only [Packing.Input.base] at cap
  rw [mul_one,mul_pow,← pow_mul,mul_comm k c] at cap
  obtain ⟨eq,lim⟩ := survey_eq _ (Tables.scheduleFor n k hk hn).property.2
    (concreteKit (Packing.enough n)) src
  exact ⟨eq,lim.trans ((visits_le _ _ _ _).trans (Nat.mul_le_mul_right _ cap))⟩

#print axioms source_clock

end Hazard.Build.Direct.Flat
