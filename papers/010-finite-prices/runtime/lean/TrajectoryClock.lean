import RoutesClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α : Type} {Γ : Ctx α}
  {I : α → Type} [∀ x, Radix (I x)] {P : Type} [Radix P] {m : α → ℕ}

def visit {A B : Type} {n : ℕ} (G : Net A B) (v : Walk.Path A B n) : ℕ → A
 | 0 => v.1
 | j+1 => if h : j < n then (G (visit G v j,v.2 ⟨j,h⟩)).1 else v.1

lemma transfer {A B : Type} {n : ℕ} (G : Net A B) (v : Walk.Path A B (n+1)) (j : ℕ)
    (hj : j ≤ n) : visit G v (j+1) = visit G (one G n v).1 j := by
  induction j with
  | zero => rw [visit.eq_2,dif_pos (Nat.zero_lt_succ n)]; rfl
  | succ j ih =>
    rw [visit,dif_pos (show j+1<n+1 by omega),ih (by omega),visit.eq_2 G (one G n v).1,
      dif_pos (show j<n by omega)]
    rfl
lemma site_visit {A B : Type} {n : ℕ} (G : Net A B) (v : Walk.Path A B n) (j : Fin (n+1)) :
    site G j v = visit G v j.val := by
  induction n with
  | zero => rw [Fin.eq_zero j,site_zero]; rfl
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [site_zero]; rfl
    | succ j => rw [site_succ,ih,Fin.val_succ,transfer _ _ _ (by omega)]

lemma walkSite {G : ∀ x, Net (I x) P} (r : Rot Γ G)
    (u : Fast Γ (fun x => Radix.size (I x))) (dm : Domain Γ (fun x => Fin (m x)))
    (v : ∀ x, Walk.Path (I x) P (m x)) (h : Fast Γ (fun x => Radix.key _ (v x)))
    (i : ∀ x, Fin (m x)) (k : Fast Γ (fun x => (i x).val)) :
    Fast Γ (fun x => Radix.key _ (site (G x) (i x).castSucc (v x))) := by
  have pm : Fast Γ (fun x => Radix.size (Fin (m x) → P)) := by
    simp only [arrSize]; exact (Fast.num _).power dm.length dm.bound
  have a := Fast.parts (v:=v) h pm
  let n (x : α) := (i x).val
  let b (x : α) (j : ℕ) := visit (G x) (v x) j
  let f (x : α) (j : ℕ) := Radix.key _ (b x j)
  have s : Small Γ n := dm.bound.mono fun x => (i x).isLt.le
  have sw : Small (push Γ n) (fun z => width (f z.1 z.2.val)) := by
    apply (u.bits.lift _).mono
    intro z; exact Nat.succ_le_succ (Nat.log_mono_right ((Radix.code (b z.1 z.2.val)).isLt.le))
  have p : Fast Γ (fun x => f x (n x)) := by
    refine k.loop s f a.1 sw ?_
    let Δ := state Γ n f
    have e := Ext.state Γ n f
    have jlt (z : Step n) : z.2.val < m z.1 :=
      lt_of_le_of_lt (Nat.le_of_lt_succ z.2.isLt) (i z.1).isLt
    let j (z : Step n) : Fin (m z.1) := ⟨z.2.val,jlt z⟩
    have kj : Fast Δ (fun z => Radix.key _ (j z)) := Fast.arg 1 (fun _ => rfl) s.counter.widths
    have w := Fast.entry (v:=fun z : Step n => (v z.1).2) (i:=j) (e.fast a.2) kj
      (e.fast dm.length) (e.small dm.bound) (.num _)
    have prev : Fast Δ (fun z => f z.1 z.2.val) := Fast.arg 0 (fun _ => rfl) sw
    have res := r e (fun z => b z.1 z.2.val) (fun z => (v z.1).2 (j z)) prev w
    apply res.1.congr
    intro z; unfold f b; rw [visit.eq_2 _ _ z.2.val,dif_pos (jlt z)]
  exact p.congr fun x => by rw [site_visit]; rfl

#print axioms walkSite
end
end PriceTime
