import PairStates

/-! Computing integer quotients and binary logarithms without asking
for an externally supplied clock or an exponentially long trial list. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {m n : I → ℕ}
namespace Count

theorem cast (h : Count t m) (e : ∀ i, m i = n i) : Count t n := funext e ▸ h

theorem limited (h : Count t m) (le : ∀ i, n i ≤ m i)
    (test : ∀ {J : Type} {s : Task J} (a : Access s t) (v : J → ℕ),
      Count s v → (∀ j, v j ≤ n (a j)) →
      Runs s (fun j => Cell.flag (decide (v j < n (a j))))) : Count t n := by
  let f (i : I) (k : ℕ) := min k (n i)
  have st {J : Type} {s : Task J} (a : Access s t) (k : J → ℕ) (_ : ∀ j, k j < m (a j))
      (_ : Runs s (fun j => num (k j))) (u : Runs s (fun j => num (f (a j) (k j)))) :
      Runs s (fun j => num (f (a j) (k j+1))) := by
    have d : Count s (fun j => f (a j) (k j)) :=
      ⟨u,(h.bound.pull a).mono (fun j => (min_le_right _ _).trans (le _))⟩
    have c := test a _ d (fun _ => min_le_right _ _)
    apply (Runs.cond c d.succ.read u).cast
    intro j
    simp only [decide_eq_true_eq,f]
    split <;> congr 1 <;> omega
  have H := Runs.repeat m (fun i k => num (f i k)) h.read h.bound
    (Runs.empty.cast (by simp [f])) st
  exact ⟨H.cast (fun i => congrArg num (min_eq_right (le i))),h.bound.mono le⟩

theorem div (h : Count t m) (k : Count t n) (pos : ∀ i, 0 < n i) :
    Count t (fun i => m i / n i) := by
  apply limited h (fun _ => Nat.div_le_self _ _)
  intro J s a v u _
  apply ((u.succ.times (k.pull a)).le (h.pull a)).cast
  intro j
  exact congrArg Cell.flag (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]
                                                    exact (Nat.le_div_iff_mul_le (pos _)).symm))

theorem log (h : Count t m) (pos : ∀ i, 0 < m i) :
    Count t (fun i => Nat.log 2 (m i)) := by
  apply limited h (fun _ => Nat.log_le_self _ _)
  intro J s a v u le
  have B : Fits s (fun j => 2^(v j)) := (h.bound.pull a).mono fun j =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le j)).trans (Nat.pow_log_le_self _ (pos _).ne')
  have p := (const 2).pow u (fun _ => by decide) B
  apply ((p.times (const 2)).le (h.pull a)).cast
  intro j
  apply congrArg Cell.flag
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,← pow_succ]
  exact ⟨Nat.le_log_of_pow_le (by decide),
    fun l => (Nat.pow_le_pow_right (by decide : 0 < 2) l).trans (Nat.pow_log_le_self _ (pos _).ne')⟩

theorem len (h : Count t m) : Count t (fun i => Hazard.len (m i)) :=
  (h.succ.log (fun _ => Nat.succ_pos _)).succ

theorem width (h : Count t m) : Count t (fun i => Packing.width (m i)) := h.len.len

theorem blocks (h : Count t m) (k : Count t n) (pos : ∀ i, 0 < n i) :
    Count t (fun i => Packing.blockLimit (m i) (n i)) :=
  (h.div k pos).succ.plus (h.div k pos)

end Count

#print axioms Count.width

end Hazard.Machine
