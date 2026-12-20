import ShallowCount
import Envelope
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I : Type} [Fintype J] {n k : ℕ} {a b f : Family J}

lemma Small.up (s : Small n f) (hn : n ≤ k) : Small k f := by
  obtain ⟨B,h,u,v⟩ := s
  exact ⟨B,h.trans (Nat.pow_le_pow_right (by decide) hn),u,v⟩

lemma Split.up (s : Split n f) : Split (n+1) f := by
  obtain ⟨x,y,h,r,e⟩ := s
  exact ⟨x,y,h.up,r.up,e⟩

def takeLine (a : Family J) : Gate (Option J) (V J) := ⟨a,a,fun _ => .inr rfl⟩
def depthCap (J : Type) [Fintype J] (n : ℕ) := (n+2)*(2*Fintype.card J+1)

lemma space_cap (J : Type) [Fintype J] (n : ℕ) : bitsNeeded J n ≤ depthCap J n := by
  unfold bitsNeeded depthCap
  nlinarith

structure Shape (n : ℕ) (f : Family J) (l : Tape (Option J) (V J)) : Prop where
  split : Split n f
  count : l.length + 1 ≤ 2^n
  wires : ∀ t ∈ l, Regular n t.z ∧ Split n t.z
  tree : ∀ {I : Type} (ix : I → J), Height (l.map (crop ix)) n (part ix f)

def Built (n : ℕ) (f : Family J) := ∃ l, Shape n f l

lemma Built.base {v : Line J} (r : Regular 0 (fun _ => v)) : Built 0 (fun _ => v) := by
  have z : Regular 0 (fun _ : V J => 0) := by
    refine ⟨fun _ _ => ⟨0,by simp⟩,fun p q s hs _ => ?_⟩
    simp [hs]
  exact ⟨[],⟨_,_,⟨r,fun _ _ => le_rfl⟩,⟨z,fun _ _ => le_rfl⟩,by funext p; simp⟩,
    by simp,by simp,fun ix => .leaf _⟩

lemma Built.join (u : Built n a) (v : Built n b) (r : Regular (n+1) f)
    (s : Split n a → Split n b → Split (n+1) f)
    (br : ∀ {I : Type} (ix : I → J), Two (part ix f) (part ix a) (part ix b)) :
    Built (n+1) f := by
  obtain ⟨l,pl⟩ := u
  obtain ⟨t,pt⟩ := v
  have h := s pl.split pt.split
  refine ⟨takeLine f :: (l++t),h,?_,?_,?_⟩
  · simp only [List.length_cons,List.length_append,pow_succ]
    have := pl.count
    have := pt.count
    omega
  · intro j hj
    simp only [List.mem_cons,List.mem_append] at hj
    rcases hj with rfl|e|e
    · exact ⟨r,h⟩
    · exact ⟨(pl.wires j e).1.up (by omega),(pl.wires j e).2.up⟩
    · exact ⟨(pt.wires j e).1.up (by omega),(pt.wires j e).2.up⟩
  intro I ix
  simp only [List.map_cons,List.map_append]
  exact .step ((pl.tree ix).weaken fun g hg => List.mem_cons_of_mem _ (List.mem_append_left _ hg))
    ((pt.tree ix).weaken fun g hg => List.mem_cons_of_mem _ (List.mem_append_right _ hg))
    (.read (g:=crop ix (takeLine f)) (by simp)) (br ix)

lemma fixed_eq {X : Type} {S : Set X} {f : X → V I} (e : ¬Varies f S)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : f x = f y :=
  by_contra fun h => e ⟨x,hx,y,hy,h⟩

lemma Built.plus (u : Built n a) (v : Built n b) (r : Regular (n+1) (a+b)) :
    Built (n+1) (a+b) := by
  apply u.join v r Split.plus
  intro I ix S ha hb x hx y hy ne
  exact (ne (congrArg₂ (· + ·) (fixed_eq ha hx hy) (fixed_eq hb hx hy))).elim

lemma Built.minus (u : Built n a) (v : Built n b) (r : Regular (n+1) (a-b)) :
    Built (n+1) (a-b) := by
  apply u.join v r Split.minus
  intro I ix S ha hb x hx y hy ne
  exact (ne (congrArg₂ (· - ·) (fixed_eq ha hx hy) (fixed_eq hb hx hy))).elim

lemma Built.higher (u : Built n a) (v : Built n b) (r : Regular (n+1) (chooseL a b)) :
    Built (n+1) (chooseL a b) := by
  apply u.join v r Split.maximum
  intro I ix S ha hb x hx y hy ne z hz
  have either (w) (hw : w ∈ S) : part ix (chooseL a b) w = part ix a x ∨
      part ix (chooseL a b) w = part ix b x := by
    by_cases q : value (a w) w ≤ value (b w) w
    · right
      rw [← fixed_eq hb hw hx]
      funext i; simp [part,chooseL,q]
    · left
      rw [← fixed_eq ha hw hx]
      funext i; simp [part,chooseL,q]
  rcases either x hx with e|e <;> rcases either y hy with g|g <;>
    rcases either z hz with s|s <;> rw [e,g] at ne <;> rw [s,e,g] <;> simp_all only [ne_eq] <;> tauto

end
end Astra.Finite
