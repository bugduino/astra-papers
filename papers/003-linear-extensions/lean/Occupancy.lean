import Normalize
import Mathlib.Tactic.FinCases

/-!
Every variable of the two-circuit system is used. Even inactive inputs
have a slack test. Thus no enumeration is needed to choose padding rows.
-/
namespace Study003.Compiler
open Gates Link
variable {V : Type} {n m k l : ℕ}

theorem gate_covers (w : Fin n → V) (g : Op n) (f : Local g → V) (u : Local g) :
    f u ∈ (gate w g f).flatMap vars := by
  cases g with
  | const _ => cases u; simp [gate,vars,one]
  | neg _ => cases u; simp [gate,vars,two,pos]
  | conj _ _ =>
    change Fin 6 at u
    fin_cases u <;> simp [gate,vars,two,three,pos,neg]

theorem rows_cover (p : Circuit n m) (w : Fin n → V) (f : Extra p → V) (u : Extra p) :
    f u ∈ (rows p w f).flatMap vars := by
  induction p with
  | done => exact Empty.elim u
  | step g c ih =>
    rw [rows,List.flatMap_append,List.mem_append]
    cases u with
    | inl i => exact .inl (gate_covers w g _ i)
    | inr i => exact .inr (ih _ _ i)

theorem side_covers (p : Circuit n m) (i : Fin m) (a : Atom V) (w : Side p → V) :
    a.var ∈ (side p i a w).flatMap vars ∧
    ∀ v, w v ∈ (side p i a w).flatMap vars := by
  simp only [side,List.flatMap_append,List.mem_append,List.flatMap_cons,vars,
    three,List.flatMap_nil,List.append_nil,List.mem_cons]
  refine ⟨.inl (.inr (.inl trivial)),?_⟩
  rintro (j|j|(_|j))
  · apply Or.inr
    apply List.mem_flatMap.mpr
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,by simp [vars,three,pos]⟩
  · exact .inl (.inl (rows_cover p _ _ j))
  · exact .inl (.inr (.inr (.inr (.inl rfl))))
  · apply Or.inr
    apply List.mem_flatMap.mpr
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,by simp [vars,three,pos]⟩

theorem full (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l)
    (v : Vars p q) : v ∈ (system p q i j).flatMap vars := by
  have a := side_covers p i (neg none) (left p q)
  have b := side_covers q j (pos none) (right p q)
  rw [system,List.flatMap_append,List.mem_append]
  rcases v with _|⟨v|v⟩
  · exact .inl a.1
  · exact .inl (a.2 v)
  · exact .inr (b.2 v)

theorem no_padding_of_full [Fintype V] (bs : List (Block V))
    (hf : ∀ v, v ∈ bs.flatMap vars) : pad bs = bs := by
  classical
  have h : absent bs = ∅ := by
    ext v
    have H : v ∉ absent bs := by
      unfold absent
      simp only [Finset.mem_filter]
      exact fun h => h.2 (hf v)
    simp [H]
  simp [pad,h]

theorem no_padding (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l) :
    pad (system p q i j) = system p q i j :=
  no_padding_of_full _ (full p q i j)

#print axioms no_padding

end Study003.Compiler
