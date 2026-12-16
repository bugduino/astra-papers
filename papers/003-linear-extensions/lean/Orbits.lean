import Graph
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Algebra.Order.Field

/-!
Symmetrizing the two endpoint sums on a strictly positive discrete grid.
No independence assumption is made on the coordinates after imposing
injectivity. Each permutation reindexes the entire allowed set.
-/
namespace Study003.Graph
noncomputable section
open Classical Finset Study003.Orders
open Study003.Link (Test terminal)

variable {U G : Type} [Fintype U] [Fintype G] {m : ℕ}

def signal (t : Test) (rs : Rows U) (p q : U) (z : U → ℝ) :=
  terminal t ⟨z p,z q⟩ * eval z rs

def orbit (P : G → Equiv.Perm U) (f : (U → ℝ) → ℝ) (z : U → ℝ) :=
  ∑ g, f (z ∘ P g)

def switchLabel (p : Equiv.Perm U) (y : Label U m) : Label U m :=
  ⟨y.val ∘ p,y.property.comp p.injective⟩

omit [Fintype U] in
theorem switch_back (p : Equiv.Perm U) (y : Label U m) :
    switchLabel p.symm (switchLabel p y) = y := by
  apply Subtype.ext
  funext u
  simp [switchLabel]

theorem switch_mem (p : Equiv.Perm U) {y : Label U m} (h : y ∈ interior U m) :
    switchLabel p y ∈ interior U m :=
  mem_filter.mpr ⟨mem_univ _,fun u => (mem_filter.mp h).2 (p u)⟩

theorem relabel (p : Equiv.Perm U) (m : ℕ) (f : (U → ℝ) → ℝ) :
    ∑ y ∈ interior U m, f (coord y ∘ p) = ∑ y ∈ interior U m, f (coord y) := by
  refine sum_bij' (fun y _ => switchLabel p y) (fun y _ => switchLabel p.symm y)
    (fun _ h => switch_mem _ h) (fun _ h => switch_mem _ h)
    (fun _ _ => switch_back _ _) (fun y _ => switch_back p.symm y) (fun _ _ => rfl)

theorem orbit_sum (P : G → Equiv.Perm U) (m : ℕ) (f : (U → ℝ) → ℝ) :
    ∑ y ∈ interior U m, orbit P f (coord y) =
      (Fintype.card G : ℝ) * ∑ y ∈ interior U m, f (coord y) := by
  unfold orbit
  rw [sum_comm]
  simp only [relabel, sum_const,card_univ,nsmul_eq_mul]

theorem orbit_endpoints (P : G → Equiv.Perm U) (hm : 0 < m)
    (t : Test) (rs : Rows U) (p q : U) :
    ∑ y ∈ interior U m, orbit P (signal t rs p q) (coord y) =
      (Fintype.card G : ℝ) * interiorSum t (Rel rs) m p q := by
  rw [orbit_sum,interiorSum]
  simp only [endpoint,scaled_rows _ hm,signal]

omit [Fintype U] in
theorem minimum_cont (ps : List U) : Continuous (fun z : U → ℝ => minimum z ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons u us ih => exact (continuous_apply u).min ih

omit [Fintype U] in
theorem eval_cont (rs : Rows U) : Continuous (fun z => eval z rs) := by
  induction rs with
  | nil => exact continuous_const
  | cons r rs ih => exact (minimum_cont r).mul ih

omit [Fintype U] in
theorem signal_cont (t : Test) (rs : Rows U) (p q : U) {z : U → ℝ} (h : z p ≠ z q) :
    ContinuousAt (signal t rs p q) z := by
  have hp := (continuous_apply (π := fun _ : U => ℝ) p).continuousAt (x := z)
  have hq := (continuous_apply (π := fun _ : U => ℝ) q).continuousAt (x := z)
  unfold signal
  apply ContinuousAt.mul _ (eval_cont rs).continuousAt
  cases t with
  | leaf => exact hq.sub hp
  | order =>
    rcases lt_or_gt_of_ne h with h | h
    · apply (continuousAt_const (y := (1:ℝ))).congr
      exact (hp.eventually_lt hq h).mono (fun x hx => (if_pos hx).symm)
    · apply (continuousAt_const (y := (-1:ℝ))).congr
      refine (hq.eventually_lt hp h).mono (fun x hx => ?_)
      simp only [terminal,if_neg (not_lt.mpr hx.le),if_pos hx]

omit [Fintype U] in
theorem orbit_cont (P : G → Equiv.Perm U) (t : Test) (rs : Rows U)
    (p q : U) {z : U → ℝ} (h : ∀ g, z (P g p) ≠ z (P g q)) :
    ContinuousAt (orbit P (signal t rs p q)) z := by
  have aux (s : Finset G) :
      ContinuousAt (fun x => ∑ g ∈ s, signal t rs p q (x ∘ P g)) z := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact continuousAt_const
    | insert i s hi ih =>
      simp only [sum_insert hi]
      refine ContinuousAt.add ?_ ih
      have hh : Continuous (fun x : U → ℝ => x ∘ P i) :=
        continuous_pi fun j => continuous_apply (P i j)
      exact (signal_cont t rs p q (z := z ∘ P i) (h i)).comp (f := fun x : U → ℝ => x ∘ P i) hh.continuousAt
  exact aux univ

/-- Pair labels are canonicalized using the orientation of the smaller entry. -/
abbrev Upper (I J : Type) := (I × Bool) ⊕ J

variable {I J : Type}

def flipAt (b : I → Bool) : Upper I J → Upper I J
  | .inl (i,j) => .inl (i,j ^^ b i)
  | .inr u => .inr u

theorem flip_twice (b : I → Bool) (x : Upper I J) : flipAt b (flipAt b x) = x := by
  rcases x with (⟨i,j⟩|u)
  · cases h : b i <;> cases j <;> simp [flipAt,h]
  · rfl

def flipPerm (b : I → Bool) : Equiv.Perm (Upper I J) :=
  ⟨flipAt b,flipAt b,flip_twice b,flip_twice b⟩

theorem flip_comp (a b : I → Bool) (x : Upper I J) :
    flipPerm a (flipPerm b x) = flipPerm (fun i => b i ^^ a i) x := by
  rcases x with (⟨i,j⟩|u)
  · simp [flipPerm,flipAt,Bool.xor_assoc]
  · rfl

theorem orbit_flip [Fintype I] (f : (Upper I J → ℝ) → ℝ)
    (z : Upper I J → ℝ) (a : I → Bool) :
    orbit flipPerm f (z ∘ flipPerm a) = orbit flipPerm f z := by
  let e (b : I → Bool) := fun i => b i ^^ a i
  have inv (b : I → Bool) : e (e b) = b := by
    funext i
    unfold e
    cases b i <;> cases a i <;> rfl
  refine sum_bij' (fun b _ => e b) (fun b _ => e b)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun b _ => inv b)
    (fun b _ => inv b) ?_
  intro b _
  exact congrArg f (funext fun x => congrArg z (flip_comp a b x))

def Ordered (z : Upper I J → ℝ) :=
  ∀ i, z (.inl (i,false)) < z (.inl (i,true))

theorem sort_pairs {z : Upper I J → ℝ}
    (h : ∀ i, z (.inl (i,false)) ≠ z (.inl (i,true))) :
    ∃ a : I → Bool, Ordered (z ∘ flipPerm a) := by
  let a := fun i => decide (z (.inl (i,true)) < z (.inl (i,false)))
  refine ⟨a,fun i => ?_⟩
  rcases lt_or_gt_of_ne (h i) with e | e
  · simpa [a,flipPerm,flipAt,not_lt.mpr e.le] using e
  · simp [a,flipPerm,flipAt,e]

theorem ordered_test [Fintype I] [Fintype J] (f : (Upper I J → ℝ) → ℝ) (P : ℝ → Prop)
    (good : ∀ z, Function.Injective z → (∀ u, 0 < z u ∧ z u < 1) →
      Ordered z → P (orbit flipPerm f z))
    (y : Label (Upper I J) m) (hy : y ∈ Orders.interior (Upper I J) m) :
    P (orbit flipPerm f (coord y)) := by
  have inj : Function.Injective (coord y) := by
    intro x w he
    apply y.2
    exact le_antisymm (not_lt.mp (fun h => (coord_lt y w x).mpr h |>.ne he.symm))
      (not_lt.mp (fun h => (coord_lt y x w).mpr h |>.ne he))
  obtain ⟨a,ha⟩ := sort_pairs (z := coord y) (fun _ => inj.ne (by simp))
  rw [← orbit_flip _ _ a]
  exact good _ (inj.comp (flipPerm a).injective) (fun _ => coord_range y hy _) ha

#print axioms ordered_test
#print axioms orbit_endpoints
#print axioms orbit_cont

end
end Study003.Graph
