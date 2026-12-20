import LexTape
namespace Astra.Finite.Lex
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {d : ℕ} {a b : V I} {q r : List (V I)}
variable {l : Ledger I} {f g : Fn I} {u v : Angles I} {E : Finset (V I)}

lemma equal_on (wf : Wire l u) (x : V I)
    (e : ∀ t ∈ l, form (t.z q) x = form (t.z r) x) :
    form (u q) x = form (u r) x := by
  induction wf with
  | fixed => rfl
  | read h => exact e _ h
  | add _ _ h1 h2 =>
    have h (a b : V I) : form (a+b) x = form a x + form b x := by
      simp [form,add_mul,sum_add_distrib]
    simp only [Pi.add_apply,h,h1,h2]
  | sub _ _ h1 h2 => simp only [Pi.sub_apply,fs,h1,h2]
  | scale c _ ih =>
    have h (a : V I) : form (c • a) x = c * form a x := by simp [form,mul_assoc,mul_sum]
    simp only [Pi.smul_apply,h,ih]

lemma common (ok : Legal l) (q r s : List (V I)) :
    ∀ t ∈ l, ∀ x ∈ q, form (t.z (q++r)) x = form (t.z (q++s)) x := by
  obtain ⟨hl,good⟩ := ok
  induction hl with
  | nil => simp
  | @next l t _ hu ih =>
    have mem := fun a ha => List.mem_append_left [t] (show a ∈ l from ha)
    have h := ih (fun a ha => good a (mem a ha))
    have same := fun x hx => equal_on hu x (fun a ha => h a ha x hx)
    intro a ha x hx
    rcases List.mem_append.mp ha with h1|h1
    · exact h a h1 x hx
    obtain rfl := List.mem_singleton.mp h1
    rw [good a ha]
    simp only [test]
    rcases coherent same r s with e|e
    · rw [e]; split <;> first | exact same x hx | rfl
    · have h1 := e x hx
      have h2 := (same x hx).symm.trans h1
      split_ifs <;> simp only [h1,h2] <;> simp [form]

def axes (I : Type) [Fintype I] := (univ : Finset I).toList.map (fun i => axis i 1)

lemma unique {q : List (V I)} (h : ∀ x ∈ axes I, x ∈ q)
    (v : V I) (hn : v ≠ 0) : plus q v ∨ plus q (-v) := by
  by_contra! hh
  apply hn
  funext i
  have he := tie hh.1 hh.2 (axis i 1) (h _ (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  simpa using he

lemma result (hs : Supports E f) (hn : Near f u) (z : V I) (hz : z ∈ E)
    (h : ∀ x ∈ axes I, x ∈ q) (better : ∀ y ∈ E, y ≠ z → plus q (z-y)) :
    u q = z := by
  by_contra bad
  obtain ⟨S,hS⟩ := hn q
  let v := u q - z
  let T := E.image (fun y => z-y)
  obtain ⟨x,hx⟩ := sep (insert v (insert (-v) (S∪T))) q
  have he := hS x (fun a ha => hx a (by simp [ha]))
  obtain ⟨high,y,hy,ey⟩ := hs x
  have eq : y = z := by
    by_contra hne
    have e := (hx (z-y) (by simp [T,mem_image_of_mem (fun y => z-y) hy])).mp (better _ hy hne)
    rw [fs] at e
    linarith [high z hz]
  have zero : form v x = 0 := by unfold v; rw [fs,←he,←ey,eq,sub_self]
  rcases unique h v (sub_ne_zero.mpr bad) with yes|yes
  · have := (hx v (by simp)).mp yes
    linarith
  · have := (hx (-v) (by simp)).mp yes
    rw [show form (-v) x = -form v x by simp [form],zero] at this
    norm_num at this
#print axioms common
#print axioms result
end
end Astra.Finite.Lex
