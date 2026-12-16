import StackLink

/-! A polynomial clock, storage bound and finite register implementation
for the same typed operation. -/
namespace Study003.Stacks
open Tape
variable {A B C D : Type} [Size A] [Size B] [Size C] [Size D]

def Fast (f : A → B) : Prop :=
  ∃ (o : Op A B) (p : ℕ → ℕ), Poly p ∧ Compiled o ∧
    ∀ x, (o.run x).1 = f x ∧ (o.run x).2 ≤ p (size x) ∧ size (f x) ≤ p (size x)

namespace Fast
variable {f : A → B} {g : B → C} {k : C → D}

theorem trans (h : Fast f) (j : Fast g) : Fast (fun x => g (f x)) := by
  obtain ⟨o,p,hp,ho,a⟩ := h
  obtain ⟨v,q,hq,hv,b⟩ := j
  refine ⟨o.seq v,_,(hp.add (substPoly hq hp)).add (.const 1),ho.seq hv,fun x => ?_⟩
  obtain ⟨r,t,s⟩ := a x
  obtain ⟨l,u,w⟩ := b (f x)
  simp only [Op.run,r,l]
  have z := mono hq s
  exact ⟨trivial,by omega,by omega⟩

theorem par (h : Fast f) (j : Fast k) : Fast (fun x : A × C => (f x.1,k x.2)) := by
  obtain ⟨o,p,hp,ho,a⟩ := h
  obtain ⟨v,q,hq,hv,b⟩ := j
  refine ⟨o.par v,_,(hp.add hq).add (.const 1),ho.par hv,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨r,t,s⟩ := a x
  obtain ⟨l,u,w⟩ := b y
  have e := mono hp (Nat.le_add_right (size x) (size y))
  have z := mono hq (Nat.le_add_left (size y) (size x))
  simp only [Op.run,r,l,szP]
  exact ⟨trivial,by omega,by omega⟩

theorem same : Fast (fun x : A => x) :=
  ⟨.pass,_,Poly.id.add (.const 1),Compiled.pass,fun _ => ⟨rfl,Nat.succ_pos _,Nat.le_succ _⟩⟩

theorem cast {u : A → B} (h : Fast f) (e : ∀ x, f x = u x) : Fast u :=
  funext e ▸ h

theorem branch {u : A → B} (h : Fast f) (j : Fast u) :
    Fast (fun x : Bool × A => if x.1 then f x.2 else u x.2) := by
  obtain ⟨o,p,hp,ho,a⟩ := h
  obtain ⟨v,q,hq,hv,b⟩ := j
  refine ⟨.branch o v,_,(hp.add hq).add (.const 1),ho.branch hv,?_⟩
  rintro ⟨t,x⟩
  have e := mono hp (Nat.le_add_left (size x) 1)
  have z := mono hq (Nat.le_add_left (size x) 1)
  obtain ⟨r,i,s⟩ := a x
  obtain ⟨l,y,w⟩ := b x
  cases t <;> simp only [Op.run,szP,szB,Bool.false_eq_true,if_false,if_true,r,l] <;>
    exact ⟨trivial,by omega,by omega⟩
end Fast

/-- The state bound applies to each prefix, including the empty one.
It is a hypothesis about storage, not a time bound for the loop. -/
theorem scan_bound (f : A → Bool → A) (g : Bool → A → A × ℕ)
    (p : ℕ → ℕ) (hp : Poly p)
    (step : ∀ b x, (g b x).1 = f x b ∧ (g b x).2 ≤ p (size x))
    (xs : Bits) (x : A) (m : ℕ)
    (h : ∀ ys : Bits, ys.length ≤ xs.length → size (ys.foldl f x) ≤ m) :
    (walk g xs x).1 = xs.foldl f x ∧
    (walk g xs x).2 ≤ xs.length * (1+p m) + 1 := by
  induction xs generalizing x with
  | nil => simp [walk]
  | cons b xs ih =>
    have u := h [] (Nat.zero_le _)
    have v := (step b x).2.trans (mono hp u)
    obtain ⟨eq,le⟩ := ih (f x b) (fun ys hy => h (b::ys) (Nat.succ_le_succ hy))
    simp only [walk,(step b x).1,List.foldl_cons,eq,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

theorem Fast.scan (f : A → Bool → A) (h : ∀ b, Fast (fun x => f x b))
    {q : ℕ → ℕ} (hq : Poly q)
    (growth : ∀ (bs : Bits) x, size (bs.foldl f x) ≤ q (bs.length + size x)) :
    Fast (fun t : Bits × A => t.1.foldl f t.2) := by
  obtain ⟨o,p,hp,ho,a⟩ := h true
  obtain ⟨v,r,hr,hv,b⟩ := h false
  let g := fun t : Bool => if t then o.run else v.run
  have step : ∀ t x, (g t x).1 = f x t ∧ (g t x).2 ≤ p (size x)+r (size x) := by
    intro t x
    cases t
    · exact ⟨(b x).1,(b x).2.1.trans (Nat.le_add_left _ _)⟩
    · exact ⟨(a x).1,(a x).2.1.trans (Nat.le_add_right _ _)⟩
  refine ⟨.scan o v,_,((Poly.id.mul ((Poly.const 1).add
    (substPoly (hp.add hr) hq))).add (.const 1)).add hq,ho.scan hv,?_⟩
  rintro ⟨bs,x⟩
  obtain ⟨eq,le⟩ := scan_bound f g _ (hp.add hr) step bs x (q (bs.length + size x))
    (fun ys hy => (growth ys x).trans (mono hq (Nat.add_le_add_right hy _)))
  exact ⟨eq,le.trans ((Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _).trans (Nat.le_add_right _ _)),
    (growth bs x).trans (Nat.le_add_left _ _)⟩

theorem Fast.count {f : A → A} (h : Fast f) {q : ℕ → ℕ} (hq : Poly q)
    (growth : ∀ n x, size (f^[n] x) ≤ q (n + size x)) :
    Fast (fun t : ℕ × A => f^[t.1] t.2) := by
  obtain ⟨o,p,hp,ho,a⟩ := h
  have H (n : ℕ) (x : A) (m : ℕ) (hm : ∀ j ≤ n, size (f^[j] x) ≤ m) :
      (repeatOp o.run n x).1 = f^[n] x ∧ (repeatOp o.run n x).2 ≤ n*(1+p m)+1 := by
    induction n generalizing x with
    | zero => simp [repeatOp]
    | succ n ih =>
      have u := (a x).2.1.trans (mono hp (hm 0 (Nat.zero_le _)))
      obtain ⟨eq,le⟩ := ih (f x) (fun j hj => by
        simpa only [Function.iterate_succ_apply] using hm (j+1) (Nat.succ_le_succ hj))
      simp only [repeatOp,(a x).1,Function.iterate_succ_apply,eq,Nat.succ_mul]
      exact ⟨trivial,by omega⟩
  refine ⟨.count o,_,((Poly.id.mul ((Poly.const 1).add
    (substPoly hp hq))).add (.const 1)).add hq,ho.count,?_⟩
  rintro ⟨n,x⟩
  obtain ⟨eq,le⟩ := H n x (q (n+size x))
    (fun j hj => (growth j x).trans (mono hq (Nat.add_le_add_right hj _)))
  exact ⟨eq,le.trans ((Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _).trans (Nat.le_add_right _ _)),
    (growth n x).trans (Nat.le_add_left _ _)⟩

#print axioms Fast.count
#print axioms Fast.scan

end Study003.Stacks
