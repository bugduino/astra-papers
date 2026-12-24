import Leaf
import Mathlib.Tactic.Abel
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {A S T P Q : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q]

namespace Scheme
variable (F : Scheme A S P) (G : Scheme A T Q)

def copy : Scheme A (S × T) (P × Q) where
  height := max F.height G.height
  send a s := (F.send a s.1, G.send a s.2)
  proj c x := (F.proj c x.1,G.proj c x.2)
  disjoint a b s t h := by
    obtain ⟨e,f⟩ := F.disjoint _ _ _ _ (congrArg Prod.fst h)
    exact ⟨e,Prod.ext f (G.disjoint _ _ _ _ (congrArg Prod.snd h)).2⟩
  add a b s t := Prod.ext (F.add a b s.1 t.1) (G.add a b s.2 t.2)
  linear c x y := Prod.ext (F.linear c x.1 y.1) (G.linear c x.2 y.2)
  reveals c hc a s h := by
    rcases le_max_iff.mp hc with u|u
    · exact F.reveals c u a s.1 (congrArg Prod.fst h)
    · exact G.reveals c u a s.2 (congrArg Prod.snd h)
  hidden c hc a := by
    obtain ⟨x,hx⟩ := F.hidden c (max_lt_iff.mp hc).1 a
    obtain ⟨y,hy⟩ := G.hidden c (max_lt_iff.mp hc).2 a
    exact ⟨(x,y),Prod.ext hx hy⟩

def splitLetter : Scheme A (A × S × T) (P × Q) where
  height := min F.height G.height
  send a s := (F.send s.1 s.2.1, G.send (a-s.1) s.2.2)
  proj c x := (F.proj c x.1,G.proj c x.2)
  disjoint a b s t h := by
    obtain ⟨e,f⟩ := F.disjoint _ _ _ _ (congrArg Prod.fst h)
    obtain ⟨g,i⟩ := G.disjoint _ _ _ _ (congrArg Prod.snd h)
    rw [e] at g
    exact ⟨(sub_left_inj.mp g),Prod.ext e (Prod.ext f i)⟩
  add a b s t := by
    apply Prod.ext (F.add s.1 t.1 s.2.1 t.2.1)
    change G.send (a+b-(s.1+t.1)) (s.2.2+t.2.2) = _
    rw [show a+b-(s.1+t.1) = a-s.1+(b-t.1) by abel,G.add]
    rfl
  linear c x y := Prod.ext (F.linear c x.1 y.1) (G.linear c x.2 y.2)
  reveals c hc a s h := by
    have H := F.reveals c (le_min_iff.mp hc).1 s.1 s.2.1 (congrArg Prod.fst h)
    have K := G.reveals c (le_min_iff.mp hc).2 (a-s.1) s.2.2 (congrArg Prod.snd h)
    simpa [H] using K
  hidden c hc a := by
    rcases min_lt_iff.mp hc with u|u
    · obtain ⟨x,hx⟩ := F.hidden c u a
      refine ⟨(a,x,0),Prod.ext hx ?_⟩
      change G.see c (a-a) 0 = 0
      rw [sub_self,G.see_zero]
    · obtain ⟨y,hy⟩ := G.hidden c u a
      refine ⟨(0,0,y),Prod.ext (F.see_zero c) ?_⟩
      change G.see c (a-0) y = 0
      rw [sub_zero]
      exact hy

end Scheme
end Candidate.Row
