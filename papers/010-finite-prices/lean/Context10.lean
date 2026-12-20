import Arithmetic
namespace Astra.Finite
noncomputable section
open Classical
variable {J : Type} [Fintype J] {l m n p k : ℕ} {f g x : Fn J} {a b c : Option (Fn J)}

def WithOp (o : Op) (f : Fn J) (a : Option (Fn J)) : Fn J :=
  match a with
  | none => f
  | some v => join o f v

def clampAt (x : Fn J) (a b c : Option (Fn J)) :=
  WithOp .high (WithOp .low (WithOp .plus x a) b) c

def combine (o : Op) (a : Option (Fn J)) (v : Fn J) :=
  some (WithOp o v a)

def Okay (J : Type) [Fintype J] (n : ℕ) (a : Option (Fn J)) : Prop :=
  ∀ v, a = some v → ∃ k ≤ n, Formula J k v

lemma Okay.up (h : Okay J n a) (e : n ≤ l) : Okay J l a := by
  intro v hv
  obtain ⟨k,le,hk⟩ := h v hv
  exact ⟨k,le.trans e,hk⟩

lemma Okay.put (h : Okay J n a) (o : Op) (t : Formula J m g) :
    Okay J (n+m) (combine o a g) := by
  intro v hv
  obtain rfl := Option.some.inj hv
  cases a with
  | none => exact ⟨m,by omega,t⟩
  | some y =>
    obtain ⟨u,hu,hm⟩ := h y rfl
    exact ⟨_,by show m+u ≤ n+m; omega,Formula.pair o t hm⟩

def Context (n : ℕ) (x f : Fn J) : Prop :=
  ∃ a b c, Okay J n a ∧ Okay J n b ∧ Okay J n c ∧ f = clampAt x a b c

lemma Context.hole (x : Fn J) : Context 0 x x :=
  ⟨none,none,none,by simp [Okay],by simp [Okay],by simp [Okay],rfl⟩

lemma Context.join (h : Context n x f) (o : Op) (t : Formula J m g) :
    Context (n+m) x (Finite.join o f g) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  have nm : n ≤ n+m := by omega
  cases o with
  | high =>
    refine ⟨a,b,combine .high c g,ha.up nm,hb.up nm,hc.put _ t,?_⟩
    cases c <;> simp [clampAt,WithOp,combine,Finite.join,sup_assoc,sup_comm,sup_left_comm]
  | low =>
    refine ⟨a,combine .low b g,c.map (· ⊓ g),ha.up nm,hb.put _ t,?_,?_⟩
    · cases c with
      | none => simp [Okay]
      | some v =>
        obtain ⟨i,hi,hu⟩ := hc v rfl
        intro u hv
        obtain rfl := Option.some.inj hv
        exact ⟨i+m,by omega,Formula.pair .low hu t⟩
    · cases c <;> cases b <;>
        simp [clampAt,WithOp,combine,Finite.join,inf_sup_left,inf_sup_right,inf_assoc,inf_comm,inf_left_comm]
  | plus =>
    have step {y} (v : Okay J n y) : Okay J (n+m) (y.map (· + g)) := by
      cases y with
      | none => simp [Okay]
      | some q =>
        obtain ⟨i,hi,hu⟩ := v q rfl
        intro u hv
        obtain rfl := Option.some.inj hv
        exact ⟨i+m,by omega,Formula.pair .plus hu t⟩
    refine ⟨combine .plus a g,b.map (· + g),c.map (· + g),ha.put _ t,step hb,step hc,?_⟩
    cases a <;> cases b <;> cases c <;>
      simp [clampAt,WithOp,combine,Finite.join,add_sup,add_inf,sup_add,inf_add,add_assoc,add_comm,add_left_comm]

def Cut (p l : ℕ) (f : Fn J) :=
  ∃ k n x, p < k ∧ k ≤ 2*p+1 ∧ k+n = l ∧ Formula J k x ∧ Context n x f

lemma Cut.extend (h : Cut p l f) (o : Op) (t : Formula J m g) :
    Cut p (l+m) (join o f g) := by
  obtain ⟨k,n,x,u,v,e,w,r⟩ := h
  exact ⟨k,n+m,x,u,v,by omega,w,r.join o t⟩

theorem cut (u : Formula J l f) (big : p < l) : Cut p l f := by
  induction u with
  | leaf a b => exact ⟨1,0,_,big,by omega,rfl,.leaf a b,.hole _⟩
  | @pair o i j a b ha hb ih jh =>
    by_cases v : p < i
    · exact (ih v).extend o hb
    by_cases w : p < j
    · rw [join_symm,add_comm]
      exact (jh w).extend o ha
    exact ⟨i+j,0,_,big,by omega,rfl,.pair _ ha hb,.hole _⟩
end
end Astra.Finite
