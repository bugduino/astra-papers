import PermSpread
import Exclusion
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! The matching search problem on arbitrary simple graphs. Designate an
arbitrary symbol o as label one, to avoid dependence on a numbering. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag Equiv
open scoped Classical

structure Graph (V E : Type) where
  ends : E → Finset V
  pair : ∀ e, (ends e).card = 2
  simple : Function.Injective ends

variable {V E X J B : Type} [DecidableEq V] [DecidableEq E] [DecidableEq B]
  [Fintype V] [Fintype E] [Fintype X] [Fintype J] [Fintype B] {n s : ℕ}

def DisjointEdges (G : Graph V E) (x : Finset E) :=
  ∀ e ∈ x, ∀ e' ∈ x, e ≠ e' → Disjoint (G.ends e) (G.ends e')

def Hits (o : B) (y : V → B) : Finset V := univ.filter (fun v => y v = o)

def Outside (G : Graph V E) (x : X → Finset E) (o : B) (Y : (V → B) → Prop)
    (i : X) (j : {y // Y y}) (e : E) :=
  e ∈ x i ∧ Disjoint (G.ends e) (Hits o j.val)

/-- The finite conclusion of Theorem 9.1 for given N,b,R and exponent loss ε. -/
def MatchAt (N b : ℕ) (R ε : ℝ) :=
  ∀ (V E X B J : Type) [Fintype V] [Fintype E] [Fintype X] [Fintype B] [Fintype J]
    [DecidableEq V] [DecidableEq E] [DecidableEq B] [Nonempty B],
    Fintype.card V = N → Fintype.card B = b →
  ∀ (G : Graph V E) (x : X → Finset E) (π : Law X) (o : B) (Y : (V → B) → Prop),
    (∀ i, DisjointEdges G (x i)) →
    (∀ T, mass π.wt (fun i => T ⊆ x i) ≤ (R ^ (T : Finset E).card)⁻¹) →
    1/2 ≤ mass (Law.uniform (V → B)).wt Y →
    DAG X {y // Y y} E J (Outside G x o Y) →
    (2:ℝ)^(R^(1-ε)) ≤ (Fintype.card J : ℝ)

def bip (n : ℕ) : Graph (Fin n ⊕ Fin n) (Fin n × Fin n) where
  ends e := {Sum.inl e.1,Sum.inr e.2}
  pair _ := by simp
  simple := by
    intro e f h
    dsimp only at h
    have hl : Sum.inl e.1 ∈ ({Sum.inl f.1,Sum.inr f.2} : Finset (Fin n ⊕ Fin n)) := by
      rw [← h]; simp
    have hr : Sum.inr e.2 ∈ ({Sum.inl f.1,Sum.inr f.2} : Finset (Fin n ⊕ Fin n)) := by
      rw [← h]; simp
    exact Prod.ext (by simpa using hl) (by simpa using hr)

theorem disjoint_perm (σ : Perm (Fin n)) : DisjointEdges (bip n) (permEdges σ) := by
  intro e he f hf hne
  have hn : e.1 ≠ f.1 := fun h => hne (Prod.ext h
    (((mem_perm.mp he).symm.trans (congrArg σ h)).trans (mem_perm.mp hf)))
  have hn' : e.2 ≠ f.2 := by rw [← mem_perm.mp he,← mem_perm.mp hf]; exact σ.injective.ne hn
  simp [bip,disjoint_left,hn,hn']

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem matching_covered (G : Graph V E) (x : Finset E) (h : DisjointEdges G x)
    (W : Finset V) (covered : ∀ e ∈ x, ¬ Disjoint (G.ends e) W) : x.card ≤ W.card := by
  have h' : ∀ e : {a // a ∈ x}, ∃ v, v ∈ G.ends e.val ∧ v ∈ W :=
    fun e => not_disjoint_iff.mp (covered _ e.property)
  choose f hf using h'
  have hc : x.attach.card ≤ W.card := by
    apply card_le_card_of_injOn f (fun e _ => (hf e).2)
    intro e _ e' _ he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (h _ e.property _ e'.property hn) (hf e).1
      (he.symm ▸ (hf e').1)
  simpa using hc

theorem atom_count (o : B) (v : V) :
    (univ.filter (fun y : V → B => y v = o)).card * Fintype.card B = Fintype.card (V → B) := by
  let D (v' : V) := if v' = v then ({o} : Finset B) else univ
  have he : univ.filter (fun y : V → B => y v = o) = Fintype.piFinset D := by
    ext y
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun h i => by by_cases hi : i = v <;> simp [D,hi,h],fun h => by simpa [D] using h v⟩
  rw [he,Fintype.card_piFinset,Fintype.card_fun,← Finset.mul_prod_erase _ _ (mem_univ v)]
  have he' : (∏ i ∈ univ.erase v, (D i).card) = ∏ _i ∈ univ.erase v, Fintype.card B := by
    refine prod_congr rfl fun i hi => ?_
    simp [D,(mem_erase.mp hi).1]
  rw [he',prod_const,show (D v).card = 1 by simp [D],one_mul,← pow_succ,
    card_erase_add_one (mem_univ _),card_univ]

theorem hit_expectation [Nonempty B] (o : B) :
    (∑ y : V → B, (Law.uniform (V → B)).wt y * (Hits o y).card) =
      (Fintype.card V : ℝ) / Fintype.card B := by
  classical
  have he (y : V → B) : ((Hits o y).card : ℝ) = ∑ v, if y v = o then (1:ℝ) else 0 := by
    simp [← sum_filter,Hits]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  have h (v : V) :
      (∑ y : V → B, (Law.uniform (V → B)).wt y * (if y v = o then 1 else 0)) =
      (Fintype.card B : ℝ)⁻¹ := by
    simp only [mul_ite,mul_one,mul_zero]
    rw [← sum_filter]
    simp only [Law.uniform, sum_const,nsmul_eq_mul,← div_eq_mul_inv]
    rw [div_eq_iff (by positivity),← div_eq_inv_mul,eq_div_iff (by positivity)]
    exact_mod_cast atom_count o v
  simp only [h,sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv]

def Small (o : B) (γ : ℝ) (n : ℕ) (y : Fin n ⊕ Fin n → B) : Prop :=
  ((Hits o y).card:ℝ) < γ*n

theorem many_small [Nonempty B] {γ : ℝ} (hn : 0 < n) (hg : 0 < γ) (o : B)
    (hb : 4 ≤ γ * Fintype.card B) :
    1/2 ≤ mass (Law.uniform (Fin n ⊕ Fin n → B)).wt (Small o γ n) := by
  let P := Law.uniform (Fin n ⊕ Fin n → B)
  have he := mass_markov (P := fun y => ¬ Small o γ n y) P.nn
    (f := fun y => ((Hits o y).card:ℝ)) (fun _ => by positivity) (t := γ*n)
    (fun _ _ h => le_of_not_gt h)
  rw [mass_neg,P.total,show P = Law.uniform _ from rfl] at he
  dsimp only at he
  rw [hit_expectation o,
      Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at he
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h : ((n:ℝ)+n)/Fintype.card B ≤ γ*n/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hb hp.le]
  apply le_of_mul_le_mul_left _ (show 0 < γ*n by positivity)
  change γ*n*(1/2) ≤ γ*n*mass P.wt (Small o γ n)
  linarith

def positiveGraph (σ : Perm (Fin n)) (e : Fin n × Fin n) :=
  decide (e ∈ permEdges σ)

def coverGraph (T : Finset (Fin n ⊕ Fin n)) (e : Fin n × Fin n) :=
  decide (¬Disjoint ((bip n).ends e) T)

def Separates (γ : ℝ) (C : Circuit (Fin n × Fin n) s) :=
  ∀ (σ : Perm (Fin n)) (T : Finset (Fin n ⊕ Fin n)), (T.card:ℝ) < γ*n →
    C.eval (coverGraph T) < C.eval (positiveGraph σ)

theorem bip_dag {γ : ℝ} (hn : 0 < n) (o : B) (C : Circuit (Fin n × Fin n) s)
    (h : Separates γ C) :
    Nonempty (DAG (Perm (Fin n)) {y // Small o γ n y} (Fin n × Fin n)
      (Circuit.Positions s) (Outside (bip n) permEdges o (Small o γ n))) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply C.comparison_dag positiveGraph (fun y => coverGraph (Hits o y.val)) _
    (fun σ y => h σ _ y.property)
  intro e
  refine ⟨e,fun σ y hp hq => ⟨of_decide_eq_true hp,?_⟩⟩
  simpa [coverGraph] using hq

theorem finite_gap {b : ℕ} {γ ε : ℝ} (hn : 0 < n) (hg : 0 < γ) (hb : 4 ≤ γ * b)
    (C : Circuit (Fin n × Fin n) s) (h : Separates γ C)
    (lower : MatchAt (2*n) b (n/Real.exp 1) ε) :
    (2:ℝ)^(((n:ℝ)/Real.exp 1)^(1-ε)) ≤ 3*s+1 := by
  have hp : 0 < b := Nat.pos_of_ne_zero (by intro h0; norm_num [h0] at hb)
  let o : Fin b := ⟨0,hp⟩
  haveI : Nonempty (Fin b) := ⟨o⟩
  obtain ⟨D⟩ := bip_dag hn o C h
  have hh := lower _ _ _ _ _ (by simp [Fintype.card_sum,two_mul]) (Fintype.card_fin b)
    (bip n) permEdges (Law.uniform _) o _ disjoint_perm (perm_spread hn)
    (many_small hn hg o (by simpa using hb)) D
  rw [Circuit.card_positions] at hh
  push_cast at hh
  exact hh

end Comparison.Matching
