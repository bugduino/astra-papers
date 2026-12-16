import InputRows
import Reduction

/-!
The executable output uses equality rows in the order of the last
occurrences of the old names. Permuting these rows preserves the signed
count and the occurrence bounds. The allocated graph is constructed on
this output order itself.
-/
namespace Study003.Stream
open Gates Compiler
open Emit (erase Row)
open Link (Block gap)
open Graph.Alloc
variable {V : Type} {n m k l : ℕ}

theorem perm_properties [Fintype V] {a b : List (Block V)} (h : a.Perm b) (s : V) :
    (Normal a ↔ Normal b) ∧ gap s a = gap s b := by
  classical
  have he (x : V → Bool) : sat x a ↔ sat x b := by
    unfold sat
    simp only [h.mem_iff]
  constructor
  · unfold Normal
    simp only [(h.flatMap_right vars).count_eq]
  · exact gap_congr (Equiv.subtypeEquiv (Equiv.refl _) he) (fun _ => rfl)

theorem realize [Fintype V] [DecidableEq V] (bs : List (Block V))
    (hf : ∀ i, i ∈ bs.flatMap vars) (s : V) (rs : List (Row V)) (hr : bs.map erase = rs) :
    ∃ out : List (Block (Tag (repeatCount rs))),
      out.map erase = normalizeRows rs ∧ Normal out ∧
      gap (lastCopy rs s) out = gap s bs ∧ out.length = (normalize bs).length ∧
      Fintype.card (Tag (repeatCount rs)) = Fintype.card (Split bs) := by
  subst rs
  unfold normalizeRows lastCopy
  generalize hd : repeatCount (bs.map erase) = d
  have he : d = copies bs := hd.symm.trans (count_eq bs hf)
  clear hd
  subst d
  let ns := ((bs.map erase).flatMap symbols).dedup
  have hns (v : V) : v ∈ ns := by
    simpa only [ns,List.mem_dedup,erase_symbols] using hf v
  let es := edges (copies bs) ns
  let out := tagAll (copies bs) (fun _ => 0) bs ++ es.map equality
  have hp : out.Perm (normalize bs) := by
    have hh := edges_perm (copies bs) ns (List.nodup_dedup _) hns
    unfold normalize
    conv_rhs => lhs; arg 3; rw [no_padding_of_full bs hf]
    exact (hh.map equality).append_left _
  obtain ⟨hn,hg⟩ := perm_properties hp (signCopy bs s)
  refine ⟨out,?_,hn.mpr (normal _),hg.trans (normalize_gap _ _),hp.length_eq,rfl⟩
  unfold out
  rw [List.map_append, erase_number, List.map_map]
  rfl

section
variable (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l)

abbrev Keys :=
  letI := namesDec p q
  Tag (repeatCount (inputRows p q i j))

def outputRows : List (Row (Keys p q i j)) :=
  letI := namesDec p q
  normalizeRows (inputRows p q i j)

def outputSign : Keys p q i j :=
  letI := namesDec p q
  lastCopy (inputRows p q i j) none

theorem concrete :
    ∃ bs : List (Block (Keys p q i j)),
      bs.map erase = outputRows p q i j ∧ Normal bs ∧
      bs.length ≤ 4 * budget n m k l ∧
      Fintype.card (Keys p q i j) ≤ 3 * budget n m k l ∧
      gap (outputSign p q i j) bs = (Fintype.card (p.Accepted i) : ℝ) -
        (Fintype.card (q.Accepted j) : ℝ) := by
  letI := namesDec p q
  obtain ⟨bs,hr,hn,hg,hl,hc⟩ :=
    realize _ (full p q i j) none _ (erase_system p q i j)
  have size := output_size p q i j
  refine ⟨bs,hr,hn,hl.le.trans size.2,hc.le.trans size.1,?_⟩
  exact hg.trans ((normalize_gap _ none).symm.trans (output_gap p q i j))

#print axioms concrete
end

end Study003.Stream
