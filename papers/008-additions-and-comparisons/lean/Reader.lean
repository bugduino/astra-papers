import Measured
namespace Astra.Sweep
noncomputable section
open Classical Finset CNF
variable {P M c N : ℕ}

def checkBody (z : Fin c → Fin 3 → Bool × Fin (2^width (4*P))) (x : Bits (4*P)) :=
  map (fun v => v.1 ∧ v.2) (pair
    (allAt fun i => allAt fun j => one (1 ≤ (z i j).2.val ∧ (z i j).2.val ≤ 4*P))
    (allAt fun i => existsAt fun j => existsAt fun k : Fin (4*P) =>
      one (k.val+1 = (z i j).2.val ∧ x k ≠ (z i j).1)))

lemma body_out (z : Fin c → Fin 3 → Bool × Fin (2^width (4*P))) (x : Bits (4*P)) :
    (checkBody z x).out = body z x := rfl
lemma body_cost (z : Fin c → Fin 3 → Bool × Fin (2^width (4*P))) (x : Bits (4*P)) :
    (checkBody z x).ticks = c*3+c*(3*(4*P)) := by
  simp [checkBody,map,pair,allAt,existsAt,collect,one]

def readFormula (q : Bits P) (x : Bits (4*P)) : Sweep Prop :=
  let v := (header P).get (window q 0 (front P))
  let a := front P + v.1.val
  let len := v.2.val * stride P
  if a + len ≤ P then checkBody ((clauses P v.2.val).get (window q a len)) x
  else one False

lemma formula_out (q : Bits P) (x : Bits (4*P)) :
    (readFormula q x).out = parse q x := by
  unfold readFormula parse
  dsimp only
  split <;> simp_all only [body_out,one,true_and,false_and]

lemma formula_cost (q : Bits P) (x : Bits (4*P)) :
    (readFormula q x).ticks ≤ 1+3*P+12*P^2 := by
  unfold readFormula
  dsimp only
  split
  next h =>
    let v := (header P).get (window q 0 (front P))
    have hb : v.2.val ≤ P := clauses_fit (by unfold need; unfold v; omega)
    rw [body_cost]
    change v.2.val*3+v.2.val*(3*(4*P)) ≤ _
    nlinarith
  next => simp [one]; omega

def tail (x : Bits M) : Sweep Prop :=
  let zero := allAt (fun i => one (x i = false))
  if h : 0 < M then
    let fit := CNF.fits h
    let pad := allAt (fun i : Fin M => one (5*room M < i.val → x i = false))
    let sat := readFormula (fun i => x (pins fit (.inl i))) (x ∘ assignment fit)
    map (fun v => v.1 ∨ (x (pins fit (.inr 0)) = true ∧ v.2.1 ∧ v.2.2))
      (pair zero (pair pad sat))
  else zero

lemma tail_out (x : Bits M) : (tail x).out = side M x := by
  have he : (∀ i, x i = false) ↔ x = (fun _ => false) :=
    ⟨fun h => funext h,fun h i => congrFun h i⟩
  unfold tail side
  dsimp only
  split <;> simp only [map,pair,allAt,collect,one,he,flagTest,formula_out]

lemma tail_cost (x : Bits M) : (tail x).ticks ≤ 1+5*M+12*M^2 := by
  unfold tail
  dsimp only
  split
  next h =>
    have hp : room M ≤ M := by unfold room; omega
    simp only [map,pair,allAt,collect,one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
    have hc := formula_cost (fun i => x (pins (CNF.fits h) (.inl i))) (x ∘ assignment (CNF.fits h))
    have hs := Nat.pow_le_pow_left hp 2
    omega
  next => simp [allAt,map,collect,one]; omega

#print axioms tail_out
#print axioms tail_cost
end
end Astra.Sweep
