import SearchSizes
namespace Astra.Walk
noncomputable section

/-- All of these maps just split a vector, group coordinates or use a
    single table of constant size. They are used in both directions. -/
inductive Wiring : {I J : Type} → I ≃ J → Prop
 | cons (P : Type) (n) : Wiring (split P n)
 | pair (n) : Wiring (halve n)
 | gear : Wiring gearbox
 | fixed : Wiring frame

/-- A straight-line rotation program. Charge one for the local wiring
    at each composition, two for a conjugation. Each of the two atomic
    lookup tables has fixed size, independent of the graph order. -/
inductive Steps : {I P : Type} → Net I P → ℕ → Prop
 | empty (I P : Type) : Steps (loops I P) 1
 | small : Steps smallWalk 1
 | micro : Steps tiny 1
 | seq {I P Q : Type} {G : Net I P} {H : Net I Q} {a b : ℕ} :
     Steps G a → Steps H b → Steps (chain G H) (a+b+1)
 | parallel {I P : Type} {G : Net I P} {a : ℕ} :
     Steps G a → Steps (tensor G) (2*a+1)
 | mix {I P Q : Type} {G : Net I P} {H : Net P Q} {a b : ℕ} :
     Steps G a → Steps H b → Steps (zig G H) (a+2*b+1)
 | ports {I P Q : Type} {G : Net I P} {e : Q ≃ P} {a : ℕ} :
     Steps G a → Wiring e → Steps (rename G e) (a+2)
 | vertices {I P J : Type} {G : Net I P} {e : J ≃ I} {a : ℕ} :
     Steps G a → Wiring e → Steps (relabel G e) (a+2)
 | more {I P : Type} {G : Net I P} {a b : ℕ} : Steps G a → a ≤ b → Steps G b

lemma Steps.repeat {I P : Type} {G : Net I P} {a : ℕ} (h : Steps G a) (n : ℕ) :
    Steps (walks G n) (1+n*(a+3)) := by
  induction n with
  | zero => rw [walks,zero_mul,add_zero]; exact .empty _ _
  | succ n ih =>
    rw [walks,Nat.succ_mul]
    exact .more (.ports (.seq ih h) (.cons _ _)) (by omega)

lemma tower_steps (n : ℕ) : Steps (base n) (10*2^n-9) := by
  induction n with
  | zero => exact .empty _ _
  | succ n ih =>
    have := Nat.two_pow_pos n
    exact .more (.vertices (.mix (.ports (.seq ih ih) .fixed) .small) (.cons _ _))
      (by rw [pow_succ]; omega)

lemma fast_steps (n : ℕ) : Steps (fast n) (5*4^n-4) := by
  induction n with
  | zero => exact .empty _ _
  | succ n ih =>
    have h : 0 < 4^n := by positivity
    rw [fast]
    exact .more (.vertices (.mix (.ports (.parallel (.seq ih ih)) .gear) .micro) (.pair _))
      (by rw [pow_succ]; omega)

theorem run_steps (m : ℕ) : Steps (run m) (1024*(m+1)^2) := by
  have hw := (width m).2.2
  have h : 0 < (m+1)^2 := by positivity
  exact .more ((fast_steps _).repeat 40) (by omega)

theorem long_steps (i : ℕ) : Steps (long i) (512*Finite.Fixed.M i) := by
  have hh : 2^i ≤ Finite.Fixed.M i := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ 84*i)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have := Nat.two_pow_pos i
  exact .more ((tower_steps _).repeat 40) (by omega)
#print axioms run_steps
#print axioms long_steps
end
end Astra.Walk
