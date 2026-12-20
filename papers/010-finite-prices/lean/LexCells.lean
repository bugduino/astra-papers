import LexResult
namespace Astra.Finite.Lex
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {d : ℕ} {a b : V I} {q r : List (V I)}
variable {l : Ledger I} {f g : Fn I} {u v : Angles I} {E : Finset (V I)}
variable {D : Type} [Fintype D]

def check (H : D → V I) := (univ : Finset D).toList.map H
def below (q : List (V I)) := {a | ∃ b, a = q++b}
def priorities (a : Fin d → I) (v : Fin d → Bool) :=
  List.ofFn (fun j => axis (a j) (sign (v j)))
def cell (q : List (V I)) (a : Fin d → I) (v : Fin d → Bool) :=
  below (q ++ priorities a v)

lemma locked (ok : Legal l) (H : D → V I) : Safe (below (check H)) (nullspace H) l := by
  rintro t ht _ ⟨r,rfl⟩ _ ⟨s,rfl⟩ j
  rw [fs,sub_eq_zero]
  exact common ok _ _ _ _ ht _ (List.mem_map.mpr ⟨j,by simp,rfl⟩)

lemma visit (ok : Legal l) (q : List (V I)) (y : I → Bool) (d : ℕ) :
    Path l d (below q) (fun a => cell q a (y ∘ a)) := by
  induction d generalizing q with
  | zero =>
    intro a; simp [cell,priorities]
  | succ d ih =>
    intro i
    let x := axis i (sign (y i))
    refine ⟨below (q++[x]),?_,?_,?_⟩
    · rintro _ ⟨s,rfl⟩
      exact ⟨[x]++s,List.append_assoc _ _ _⟩
    · rintro t ht _ ⟨r,rfl⟩ _ ⟨s,rfl⟩
      have hh := common ok (q++[x]) r s t ht x (by simp)
      change _ - _ = (0:ℝ)
      apply sub_eq_zero.mpr
      exact mul_right_cancel₀ (sign_ne _) (by simpa only [x,axis_apply] using hh)
    · simpa [cell,priorities,List.ofFn_succ,x,Function.comp_def] using ih (q++[x])

lemma recover (hs : Supports E f) (hn : Near f u)
    (H : D → V I) (flat : ∀ j, Flat E (H j)) (hb : Binary E)
    (y : I → Bool) (hy : word y ∈ E) (a : Fin d → I) :
    ∃ q ∈ cell (check H) a (y ∘ a), u q = word y := by
  let c := priorities a (y ∘ a)
  let t := signs y :: axes I
  refine ⟨(check H ++ c) ++ t,⟨t,rfl⟩,result hs hn _ hy ?_ ?_⟩
  · intro x hx; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  intro w hw bad
  refine keep ?_ (show plus t (word y-w) from ?_)
  · intro x hx
    rw [fs]
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      rw [flat j _ hy _ hw,sub_self]
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      simp only [axis_apply,Function.comp_apply,word,sign]
      rcases hb w hw (a j) with hh|hh <;> by_cases he : y (a j) = true <;> norm_num [he,hh]
  · have h := pin_bound (hb w hw) y bad
    exact .inl (by rw [fs]; linarith)
#print axioms visit
#print axioms recover
end
end Astra.Finite.Lex
