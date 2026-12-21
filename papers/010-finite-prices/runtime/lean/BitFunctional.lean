import BitDevice
namespace PriceTime.Binary.Meter
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {u v : ℕ} {a b c d f : Code} {i j x y z k t : Word}
lemma bump {n : ℕ} (h : (inc (encode n)).out = i) : i = encode (n+1) :=
  h.symm.trans (incr (N:=width n + 1) (by omega)).out
lemma Laps.index {g : Stepper} (h : Laps g k t i x u) : ∃ n, i = encode n := by
  induction h with
  | start => exact ⟨0,enc0.symm⟩
  | next _ _ b _ ih =>
    obtain ⟨n,rfl⟩ := ih
    exact ⟨n+1,bump b⟩
lemma noZero {g : Stepper} (s : Laps g k t i x u)
    (b : (inc i).out = []) : False := by
  obtain ⟨n,rfl⟩ := s.index
  have := bump b; simp at this
lemma prior {g g' : Stepper} (s : Laps g k t i x u) (l : Laps g' k t j y v)
    (p : (inc i).out = z) (q : (inc j).out = z) : i = j := by
  obtain ⟨n,rfl⟩ := s.index
  obtain ⟨m,rfl⟩ := l.index
  exact congrArg encode (Nat.succ.inj (enc_inj ((bump p).symm.trans (bump q))))
lemma Laps.eq {g g' : Stepper}
    (det : ∀ i j x y u v, g i j x u → g' i j y v → x = y)
    (s : Laps g k t i x u) (l : Laps g' k t i y v) : x = y := by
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
lemma Exhaust.eq {g g' : Stepper}
    (det : ∀ i j x y u v, g i j x u → g' i j y v → x = y)
    (s : Exhaust g k t x u) (l : Exhaust g' k t y v) : x = y := by
  obtain ⟨i,p,e⟩ := s
  obtain ⟨j,q,d⟩ := l
  have a : i=k := by simpa [(probe_ok ..).1] using e
  have b : j=k := by simpa [(probe_ok ..).1] using d
  subst i; subst j; exact Laps.eq det p q
lemma Tree.eq
    (ha : Same (Run a) (Run a)) (hb : Same (Run b) (Run b))
    (hc : Same (Run c) (Run c)) (hd : Same (Run d) (Run d))
    (hf : Same (Run f) (Run f))
    (p : Tree (Run a) (Run b) (Run c) (Run d) (Run f) k t x u)
    (q : Tree (Run a) (Run b) (Run c) (Run d) (Run f) k t y v) : x = y := by
  induction p generalizing y v with
  | leaf =>
    cases q with
    | leaf => rfl
    | node h => simp at h
  | node h e a1 _ b1 _ c1 _ d1 _ f1 i1 i2 i3 i4 =>
    cases q with
    | leaf => simp at h
    | node _ e' a2 x2 b2 y2 c2 r2 d2 z2 f2 =>
      cases e.symm.trans e'
      cases ha a1 a2
      cases i1 x2
      cases hb b1 b2
      cases i2 y2
      cases hc c1 c2
      cases i3 r2
      cases hd d1 d2
      cases i4 z2
      exact hf f1 f2
theorem deterministic (p : Code) : Same (Run p) (Run p) := by
  induction p with
  | val k => simp only [Same,Run]; aesop
  | arg k => simp only [Same,Run]; aesop
  | tail _ ih =>
    simp only [Same,Run]
    rintro v x y i j ⟨_,h,_⟩ ⟨_,g,_⟩; exact ih h g
  | bin o _ _ a b =>
    simp only [Same,Run]
    rintro v x y i j ⟨_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,h',g',t',_⟩
    cases a h h'; cases b g g'; exact t.symm.trans t'
  | power _ _ a b =>
    simp only [Same,Run]
    rintro v x y i j ⟨_,_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,_,h',g',t',_⟩
    cases a h h'; cases b g g'
    exact Exhaust.eq (fun _ _ _ _ _ _ a b => a.1.symm.trans b.1) t t'
  | last _ _ a b =>
    simp only [Same,Run]
    rintro v x y i j ⟨_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,h',g',t',_⟩
    cases a h h'; cases g.symm.trans g'
    apply Exhaust.eq _ t t'
    rintro _ _ _ _ _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
    rw [b u v]
  | total _ _ a b =>
    simp only [Same,Run]
    rintro v x y i j ⟨_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,h',g',t',_⟩
    cases a h h'; cases g.symm.trans g'
    apply Exhaust.eq _ t t'
    rintro _ _ _ _ _ _ ⟨_,_,u,q,_⟩ ⟨_,_,v,r,_⟩
    cases b u v; exact q.symm.trans r
  | loop _ _ _ a b d =>
    simp only [Same,Run]
    rintro v x y i j ⟨_,_,_,_,_,h,g,t,_⟩ ⟨_,_,_,_,_,h',g',t',_⟩
    cases a h h'; cases b g g'
    apply Exhaust.eq _ t t'
    intro _ _ _ _ _ _ p q
    exact d p q
  | fork _ _ _ _ _ _ _ a b c d e f g =>
    simp only [Same,Run]
    rintro v x y i j ⟨_,_,_,_,_,h,l,t,_⟩ ⟨_,_,_,_,_,h',l',t',_⟩
    cases a h h'; cases b l l'
    exact Tree.eq c d e f g t t'

lemma readUnique (p : Read i j x u) (q : Read i j y v) : x=y := by
  induction p generalizing y v with
  | stop => cases q; rfl
  | more _ h _ ih =>
    cases q with
    | more _ g r => cases h.symm.trans g; rw [ih r]

lemma outputUnique {w : Writer} {e : Env} (p : Output w e x u) (q : Output w e y v) : x=y := by
  obtain ⟨_,_,_,a,b,_⟩ := p
  obtain ⟨_,_,_,c,d,_⟩ := q
  cases deterministic _ a c
  apply Exhaust.eq _ b d
  rintro _ _ _ _ _ _ ⟨_,_,_,_,f,g,rfl,_⟩ ⟨_,_,_,_,l,m,rfl,_⟩
  rw [deterministic _ f l,deterministic _ g m]

theorem uniqueSample {s : Sampler} (p : Sample s i j k x u)
    (q : Sample s i j k y v) : x=y := by
  obtain ⟨_,_,_,_,_,a,b,c,_⟩ := p
  obtain ⟨_,_,_,_,_,d,e,f,_⟩ := q
  cases deterministic _ a d
  cases readUnique b e
  exact outputUnique c f

theorem uniqueTest (p : Decide a i x u) (q : Decide a i y v) : x=y := by
  obtain ⟨_,_,_,a,b,_⟩ := p
  obtain ⟨_,_,_,c,d,_⟩ := q
  cases readUnique a c
  exact deterministic _ b d
#print axioms uniqueSample
#print axioms uniqueTest
end PriceTime.Binary.Meter
