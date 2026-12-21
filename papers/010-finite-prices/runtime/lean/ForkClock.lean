import Clock
namespace PriceTime
open Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

lemma Poly.increasing {p : ℕ → ℕ} (h : Poly p) : Monotone p := by
  induction h with
  | num _ => exact fun _ _ _ => le_rfl
  | var => exact fun _ _ h => h
  | sum _ _ a b => exact fun _ _ h => Nat.add_le_add (a h) (b h)
  | mul _ _ a b => exact fun _ _ h => Nat.mul_le_mul (a h) (b h)
lemma Poly.subst {p q : ℕ → ℕ} (h : Poly p) (g : Poly q) : Poly (fun n => p (q n)) := by
  induction h with
  | num k => exact .num _
  | var => exact g
  | sum _ _ a b => exact .sum a b
  | mul _ _ a b => exact .mul a b
lemma Small.poly {α : Type} {Γ : Ctx α} {a : α → ℕ} (s : Small Γ a)
    {p : ℕ → ℕ} (q : Poly p) : Small Γ (fun x => p (a x)) := by
  obtain ⟨_,h,e⟩ := s
  exact ⟨_,q.subst h,fun x => q.increasing (e x)⟩

/-- Mathematical specification for one recursive call. An input x at level n+1
    has four child inputs at level n. Computing them must be justified separately
    using just the parent input and the results already computed. -/
structure Plan (X : ℕ → Type) where
  key : ∀ i, X i → ℕ
  bound : ℕ → ℕ
  le : ∀ i x, key i x ≤ bound i
  act : ∀ i, X i → X i
  zero : ∀ x, act 0 x = x
  a : ∀ i, X (i+1) → X i
  b : ∀ i, X (i+1) → X i
  c : ∀ i, X (i+1) → X i
  d : ∀ i, X (i+1) → X i

abbrev NodeIn (X : ℕ → Type) := (n : ℕ) × X (n+1)
namespace Plan
variable {X : ℕ → Type} (P : Plan X)
def input (v : NodeIn X) := P.key _ v.2
def output (v : NodeIn X) := P.key _ (P.act _ v.2)
def src (f : ∀ i, X (i+1) → X i) (v : NodeIn X) := P.key _ (f _ v.2)
def ans (f : ∀ i, X (i+1) → X i) (v : NodeIn X) := P.key _ (P.act _ (f _ v.2))
def outer : Ctx (NodeIn X) := ⟨fun v => 2^v.1,fun v => [v.1,P.input v]⟩
def second (f : ∀ i, X (i+1) → X i) : Ctx (NodeIn X) :=
  ⟨P.outer.size,fun v => P.ans f v :: P.outer.args v⟩
def join : Ctx (NodeIn X) :=
  ⟨P.outer.size,fun v => [P.ans P.d v,P.ans P.c v,P.ans P.b v,P.ans P.a v,v.1,P.input v]⟩

structure Checks : Prop where
  widthIn : Small P.outer (fun v => width (P.input v))
  first : Fast P.outer (P.src P.a)
  next : Fast (P.second P.a) (P.src P.b)
  other : Fast P.outer (P.src P.c)
  finalChild : Fast (P.second P.c) (P.src P.d)
  endCall : Fast P.join P.output

structure Programs (g : ForkOps) : Prop where
  a : ∀ v, g.a (P.outer.args v) = P.src P.a v
  b : ∀ v, g.b ((P.second P.a).args v) = P.src P.b v
  c : ∀ v, g.c (P.outer.args v) = P.src P.c v
  d : ∀ v, g.d ((P.second P.c).args v) = P.src P.d v
  join : ∀ v, g.join (P.join.args v) = P.output v

variable {P} {g : ForkOps}
theorem Programs.correct (p : P.Programs g) (n) (v : X n) :
    g.go n (P.key n v) = P.key n (P.act n v) := by
  induction n with
  | zero => rw [P.zero]; rfl
  | succ n ih =>
    let z : NodeIn X := ⟨n,v⟩
    have qa := p.a z
    have qb := p.b z
    have qc := p.c z
    have qd := p.d z
    have qj := p.join z
    simp only [outer,second,Plan.join,input,output,src,ans,z] at qa qb qc qd qj
    rw [ForkOps.go]
    rw [qa,qc,ih,ih,qb,qd,ih,ih]
    exact qj

def charge (P : Plan X) (t : ForkOps) (z : NodeIn X) :=
  t.a (P.outer.args z) + t.b ((P.second P.a).args z) + t.c (P.outer.args z) +
    t.d ((P.second P.c).args z) + t.join (P.join.args z) +
    forkCharge (z.1+1) (P.input z) (P.output z)

lemma Programs.step (p : P.Programs g) (t : ForkOps) (n) (v : X (n+1)) :
    g.ticks t (n+1) (P.key _ v) = P.charge t ⟨n,v⟩ +
      (g.ticks t n (P.key n (P.a n v)) + g.ticks t n (P.key n (P.b n v)) +
       g.ticks t n (P.key n (P.c n v)) + g.ticks t n (P.key n (P.d n v))) := by
  let z : NodeIn X := ⟨n,v⟩
  have qa := p.a z
  have qb := p.b z
  have qc := p.c z
  have qd := p.d z
  have qj := p.join z
  simp only [outer,second,Plan.join,input,output,src,ans,z] at qa qb qc qd qj
  rw [ForkOps.ticks]
  simp only [qa,qc,p.correct,qb,qd,qj]
  rfl

theorem Programs.boundTime (p : P.Programs g) {t : ForkOps}
    (h : Small P.outer (P.charge t)) :
    ∃ q, Poly q ∧ ∀ n v, g.ticks t n (P.key n v) ≤ q (2^n) := by
  obtain ⟨f,hf,cap⟩ := h
  let C := forkCharge 0 (P.bound 0) (P.bound 0)
  have aux (n) (v : X n) : g.ticks t n (P.key n v) ≤ (2^n)^3 * (C + f (2^n)) := by
    induction n with
    | zero =>
      rw [ForkOps.ticks,pow_zero,one_pow,one_mul]
      apply le_trans _ (Nat.le_add_right ..)
      have a : width (P.key 0 v) ≤ width (P.bound 0) :=
        Nat.succ_le_succ (Nat.log_mono_right (P.le 0 v))
      unfold C forkCharge; gcongr
    | succ n ih =>
      rw [p.step]
      have he : P.charge t ⟨n,v⟩ ≤ f (2^n) := cap ⟨n,v⟩
      have fe : f (2^n) ≤ f (2^(n+1)) := hf.increasing (Nat.pow_le_pow_right (by decide) (by omega))
      apply le_trans (Nat.add_le_add he
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (ih _)) (ih _)))
      have big : f (2^n) ≤ (2^n)^3 * (C + f (2^n)) :=
        (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.two_pow_pos _) _))
      apply le_trans _ (Nat.mul_le_mul_left ((2^(n+1))^3) (Nat.add_le_add_left fe C))
      rw [pow_succ 2 n,mul_pow,mul_comm _ (2^3),mul_assoc]
      omega
  exact ⟨fun x => x*x*x*(C+f x),.mul (.mul (.mul .var .var) .var) (.sum (.num C) hf),
    by intro n v; simpa only [pow_succ,pow_zero,one_mul] using aux n v⟩
#print axioms Programs.correct
#print axioms Programs.boundTime
end Plan
end
end PriceTime
