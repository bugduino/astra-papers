import PairKit

/-! Generating the admissible choices and both announcement lists. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}
open Fast

theorem enumerate {A : I → Type} {n : I → ℕ} {l : ∀ i, List (A i)}
    {e : ∀ i, A i → Cell} (d : ∀ i, A i) (N : Count t n)
    (h : Runs t (fun i => series (e i) (l i))) (L : Fits t (fun i => (l i).length))
    (p : ∀ i, 0 < (l i).length) (B : Fits t (fun i => (l i).length^n i)) :
    Runs t (fun i => series (vector (e i)) (functions (l i) (d i) (List.finRange (n i)))) := by
  apply (Runs.vectors d (Runs.range N) (by simpa using N.bound) h L p
    (fun _ => List.nodup_finRange _) (by simpa using B)).cast
  intro i
  simp only [vectors,series]
  apply congrArg line
  apply List.map_congr_left
  intro f _
  simp [vector,array,List.ofFn_eq_map]

theorem letters_pos (a : Case) : 0 < (letters a).length := List.length_pos_of_mem (full a 0)

def grid (a : Case) := values (bundle a)

theorem grid_len : Fits compiler (fun a => (grid a).length) := by
  apply (liftSmall (Costed.width_exp 37)).mono
  intro a
  apply le_trans _ (few_choices a)
  unfold choices indices
  rw [List.length_product]
  apply Nat.le_mul_of_pos_right
  exact List.length_pos_of_mem ((good a).allMaps (bundle a).start)

theorem grid_program : Runs compiler (fun a => series (vector elem) (grid a)) := by
  apply enumerate (A:=K) (l:=letters) (e:=fun _ => elem) (fun _ => 0)
    dim_count dataField.entries dataField.len letters_pos
  apply grid_len.mono
  intro a
  change _ ≤ (functions (letters a) 0 (List.finRange (dim a))).length
  rw [functions_length,List.length_finRange]

theorem idx_program : Runs compiler (fun a => series index (List.finRange (palette a).length)) :=
  Runs.range palette_count
theorem idx_len : Fits compiler (fun a => (List.finRange (palette a).length).length) := by
  simpa only [List.length_finRange] using palette_count.bound

theorem choices_program : Runs compiler (fun a => series (key a) (choices a)) :=
  Runs.cross (fun _ u j => Cell.pair (vector elem u) (index j)) grid_program grid_len
    idx_program idx_len (fun _ _ _ _ _ h k => h.both k)

theorem sends_len : Fits compiler (fun a => (protocol a).first.length) :=
  (liftSmall message_size).mono fun a => (small a).1
theorem replies_len : Fits compiler (fun a => (protocol a).second.length) :=
  (liftSmall message_size).mono fun a => (small a).2

theorem sends_program : Runs compiler (fun a => series (first a) (protocol a).first) := by
  apply enumerate (A:=fun a => D a → K a) (l:=grid) (e:=fun _ => vector elem)
    (fun _ _ => 0) width_count grid_program grid_len
  · intro a
    exact List.length_pos_of_mem (values_all (good a) (fun _ => 0))
  · apply sends_len.mono
    intro a
    change _ ≤ (functions (grid a) (fun _ => 0) (List.finRange a.width)).length
    rw [functions_length,List.length_finRange]

def power (a : Case) := 2*(a.width+1)^3+1
def coeffs (a : Case) := coefficients (letters a) 0 (power a)
def polys (a : Case) := functions (letters a) 0 (List.finRange (power a))

theorem power_count : Count compiler power :=
  ((Count.const 2).times (width_count.succ.fixedPow 3)).succ

theorem coeffs_bound : Fits compiler (fun a => (coeffs a).length^a.width) := by
  apply replies_len.mono
  intro a
  change _ ≤ (functions (coeffs a) none (List.finRange a.width)).length
  rw [functions_length,List.length_finRange]

theorem coeffs_len : Fits compiler (fun a => (coeffs a).length) :=
  coeffs_bound.mono fun a => Nat.le_self_pow (width_pos a).ne' _

theorem polys_len : Fits compiler (fun a => (polys a).length) :=
  coeffs_len.mono fun a => by
    change (polys a).length ≤ (none :: (polys a).map some).length
    rw [List.length_cons,List.length_map]
    exact Nat.le_succ (polys a).length

theorem polys_program : Runs compiler (fun a => series (vector elem) (polys a)) := by
  apply enumerate (A:=K) (l:=letters) (e:=fun _ => elem)
    (fun _ => 0) power_count dataField.entries dataField.len letters_pos
  apply polys_len.mono
  intro i
  rw [polys,functions_length,List.length_finRange]

theorem options {A : I → Type} {l : ∀ i, List (A i)} {e : ∀ i, A i → Cell}
    (h : Runs t (fun i => series (e i) (l i))) (L : Fits t (fun i => (l i).length)) :
    Runs t (fun i => series (optional (e i)) (none :: (l i).map some)) :=
  Runs.empty.both (Runs.map (B:=fun i => Option (A i)) (d:=fun i => optional (e i))
    (fun _ f => some f) h L (fun _ _ _ z => z.both Runs.empty))

theorem coeffs_program : Runs compiler (fun a => series (optional (vector elem)) (coeffs a)) :=
  options polys_program polys_len

theorem coeffs_pos (i : Case) : 0 < (coeffs i).length := by
  rw [coeffs,coefficients_length]
  exact Nat.succ_pos ((letters i).length^power i)

theorem replies_program : Runs compiler (fun a => series (second a) (protocol a).second) :=
  enumerate (A:=fun a => Option (Coeffs (K a) a.width)) (l:=coeffs)
    (e:=fun _ => optional (vector elem)) (fun _ => none)
    width_count coeffs_program coeffs_len coeffs_pos coeffs_bound

theorem start_program : Runs compiler (fun a => key a (protocol a).start) :=
  (Runs.buildArray (fun i (_ : D i) => elem (0 : K i)) dim_count
    (fun a _ _ => dataField.zero.pull a)).both Runs.empty

#print axioms choices_program
#print axioms sends_program
#print axioms replies_program

end Hazard.Machine.Ink
