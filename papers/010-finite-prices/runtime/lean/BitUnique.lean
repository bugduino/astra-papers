import BitBranch
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

variable {N M u v : ℕ} {a b c d f : Code} {i j x y z k t : Word}
lemma Call.eq {o : Op} (h : Call N o x y i) (g : Call M o x y j) : i = j :=
  h.out.symm.trans g.out
lemma bump {n : ℕ} (h : Call N .plus (encode n) [true] i) : i = encode (n+1) :=
  h.eq (incr (N:=width n + 1) (by omega))
lemma Sweep.index {g : Stepper} (h : Sweep N g k t i x u) : ∃ n, i = encode n := by
  induction h with
  | start => exact ⟨0,enc0.symm⟩
  | next _ _ b _ ih =>
    obtain ⟨n,rfl⟩ := ih
    exact ⟨n+1,bump b⟩
lemma noZero {g : Stepper} (s : Sweep N g k t i x u)
    (b : Call N .plus i [true] []) : False := by
  obtain ⟨n,rfl⟩ := s.index
  have := bump b; simp at this
lemma prior {g g' : Stepper} (s : Sweep N g k t i x u) (l : Sweep M g' k t j y v)
    (p : Call N .plus i [true] z) (q : Call M .plus j [true] z) : i = j := by
  obtain ⟨n,rfl⟩ := s.index
  obtain ⟨m,rfl⟩ := l.index
  exact congrArg encode (Nat.succ.inj (enc_inj ((bump p).symm.trans (bump q))))
lemma Sweep.eq {g g' : Stepper}
    (det : ∀ i j x y u v, g i j x u → g' i j y v → x = y)
    (s : Sweep N g k t i x u) (l : Sweep M g' k t i y v) : x = y := by
  induction s generalizing y v with
  | start =>
    cases l with
    | start => rfl
    | next l _ b _ => exact (noZero l b).elim
  | next s _ p f ih =>
    cases l with
    | start => exact (noZero s p).elim
    | next l _ q a =>
      cases prior s l p q
      cases ih l
      exact det _ _ _ _ _ _ f a

def Same (a b : Engine) := ∀ ⦃v x y i j⦄, a v x i → b v y j → x = y
lemma Branch.eq
    (ha : Same (Exec N a) (Exec M a)) (hb : Same (Exec N b) (Exec M b))
    (hc : Same (Exec N c) (Exec M c)) (hd : Same (Exec N d) (Exec M d))
    (hf : Same (Exec N f) (Exec M f))
    (p : Branch N (Exec N a) (Exec N b) (Exec N c) (Exec N d) (Exec N f) k t x u)
    (q : Branch M (Exec M a) (Exec M b) (Exec M c) (Exec M d) (Exec M f) k t y v) : x = y := by
  induction p generalizing y v with
  | leaf =>
    cases q with
    | leaf => rfl
    | node h => exact (h rfl).elim
  | node h e a1 _ b1 _ c1 _ d1 _ f1 i1 i2 i3 i4 =>
    cases q with
    | leaf => exact (h rfl).elim
    | node _ e' a2 x2 b2 y2 c2 r2 d2 z2 f2 =>
      cases e.eq e'
      cases ha a1 a2
      cases i1 x2
      cases hb b1 b2
      cases i2 y2
      cases hc c1 c2
      cases i3 r2
      cases hd d1 d2
      cases i4 z2
      exact hf f1 f2
theorem deterministic (N M : ℕ) (p : Code) : Same (Exec N p) (Exec M p) := by
  induction p with
  | val k => simp only [Same,Exec]; aesop
  | arg k => simp only [Same,Exec]; aesop
  | tail _ ih =>
    simp only [Same,Exec]
    rintro v x y i j ⟨_,h,_⟩ ⟨_,g,_⟩; exact ih h g
  | bin o _ _ a b =>
    simp only [Same,Exec]
    rintro v x y i j ⟨_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,h',g',t',_⟩
    cases a h h'; cases b g g'; exact t.eq t'
  | power _ _ a b =>
    simp only [Same,Exec]
    rintro v x y i j ⟨_,_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,_,h',g',t',_⟩
    cases a h h'; cases b g g'
    exact Sweep.eq (fun _ _ _ _ _ _ a b => a.1.eq b.1) t t'
  | last _ _ a b =>
    simp only [Same,Exec]
    rintro v x y i j ⟨_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,h',g',t',_⟩
    cases a h h'; cases g.eq g'
    apply Sweep.eq _ t t'
    rintro _ _ _ _ _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
    rw [b u v]
  | total _ _ a b =>
    simp only [Same,Exec]
    rintro v x y i j ⟨_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,h',g',t',_⟩
    cases a h h'; cases g.eq g'
    apply Sweep.eq _ t t'
    rintro _ _ _ _ _ _ ⟨_,u,q⟩ ⟨_,v,r⟩
    cases b u v; exact q.eq r
  | loop _ _ _ a b d =>
    simp only [Same,Exec]
    rintro v x y i j ⟨_,_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,_,h',g',t',_⟩
    cases a h h'; cases b g g'
    apply Sweep.eq _ t t'
    intro _ _ _ _ _ _ p q
    exact d p q
  | fork _ _ _ _ _ _ _ a b c d e f g =>
    simp only [Same,Exec]
    rintro v x y i j ⟨_,_,_,_,_,h,l,t,_⟩ ⟨_,_,_,_,_,h',l',t',_⟩
    cases a h h'; cases b l l'
    exact Branch.eq c d e f g t t'
end PriceTime.Binary
