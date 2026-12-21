import CardClock
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 165000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
variable {α : Type} {Γ : Ctx α} {i N B L : α → ℕ}

lemma Fast.table (u : Fast Γ N) (s : Small Γ N) :
    Fast Γ (fun x => Cubic.index (N x)) := by
  apply u.search s (fun x i => 4096*Cubic.M i ≤ N x)
  exact ((Fast.num 4096).mul ((Fast.counter s).tableSize s.counter)).le (u.lift _)

lemma Fast.depth (u : Fast Γ L) (s : Small Γ L) :
    Fast Γ (fun x => Fixed.index (L x)) := by
  apply u.search s (fun x i => Fixed.factor (L x) * Fixed.dist i ≤ L x)
  have f : Fast Γ (fun x => Fixed.factor (L x)) :=
    (Fast.num (2^180)).mul ((u.cnf.add (.num 1)).add (((Fast.num 4).mul u).cnf))
  exact ((f.lift _).mul ((Fast.counter s).dist s.counter)).le (u.lift _)

lemma Fast.sat (u : Fast Γ L) (s : Small Γ L) (C : ℕ) :
    Fast Γ (fun x => Packed.index C (L x)) := by
  have n := (Fast.num 2).mul u
  have hn := (Small.num 2).mul s
  apply n.search hn (fun x => Packed.Fits C (L x))
  have i := Fast.counter hn
  have v := hn.counter
  have l := u.lift (fun x => 2 * L x)
  exact ((Fast.num (2^100)).le i).and (((Fast.num 1).le l).and
    ((((i.satSize v).add ((Fast.num 3).mul (i.cost v C))).le ((Fast.num 2).mul l)).and
      (((Fast.num 2).mul (l.need (i.cost v C))).le l)))

lemma Small.table (s : Small Γ N) : Small Γ (fun x => Cubic.index (N x)) :=
  s.mono (fun _ => Nat.findGreatest_le _)
lemma Small.depth (s : Small Γ L) : Small Γ (fun x => Fixed.index (L x)) :=
  s.mono (fun _ => Nat.findGreatest_le _)
lemma Small.sat (s : Small Γ L) (C : ℕ) : Small Γ (fun x => Packed.index C (L x)) :=
  ((Small.num 2).mul s).mono fun _ => Nat.findGreatest_le _

lemma Fast.labels (u : Fast Γ i) (s : Small Γ i) :
    Fast Γ (fun x => Fintype.card (Fixed.Labels (i x))) :=
  ((Fast.num (30*2^123)).mul (u.dist s)).congr fun _ => (Fixed.number _).symm

lemma Fast.cSize (u : Fast Γ i) (s : Small Γ i) :
    Fast Γ (fun x => Cubic.v (i x)) :=
  (Fast.num 2).power (((Fast.num 28).mul u).add (.num 4840))
    (((Small.num 28).mul s).add (.num 4840))

lemma Fast.cLength (u : Fast Γ i) : Fast Γ (fun x => Cubic.L (i x)) :=
  ((Fast.num 28).mul u).add (.num 5040)
lemma Fast.cScale (u : Fast Γ i) : Fast Γ (fun x => Cubic.s (i x)) :=
  (Fast.num 2).power (u.cLength.log.add (.num 1)) u.cLength.bits
lemma Fast.cK (u : Fast Γ i) (s : Small Γ i) : Fast Γ (fun x => Cubic.t (i x)) :=
  ((Fast.num (2^412)).mul u.cScale).mul ((u.cSize s).pow 2)
lemma Fast.cA (u : Fast Γ i) (s : Small Γ i) : Fast Γ (fun x => Cubic.a (i x)) := by
  have a := ((Fast.num 28).mul u).add (.num 4760)
  have sa := ((Small.num 28).mul s).add (.num 4760)
  have f := a.sub ((Fast.num 2).mul (u.cLength.log.add (.num 1)))
  exact (Fast.num (2^50)).mul ((Fast.num 2).power f (sa.mono fun _ => Nat.sub_le ..))
lemma Fast.cB (u : Fast Γ i) (s : Small Γ i) : Fast Γ (fun x => Cubic.b (i x)) :=
  ((Fast.num (2^414)).mul u.cScale).mul (u.cSize s)
lemma Fast.cD (u : Fast Γ i) (s : Small Γ i) :
    Fast Γ (fun x => Fintype.card (Cubic.D (i x))) := by
  have q := (Fast.num (2^201)).mul (u.cSize s)
  apply ((u.labels s).add ((u.cB s).mul (q.mul (u.cA s)))).congr
  intro x; simp only [Cubic.D,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; rfl

lemma Fast.cHeader (u : Fast Γ i) (s : Small Γ i) (sm : Small Γ N)
    (fit : ∀ x, 4096*Cubic.M (i x) ≤ N x) : Fast Γ (fun x => Fintype.card (Cubic.X (i x))) := by
  have h : Fast Γ (fun x => Fintype.card (Addresses (Cubic.v (i x)) (Cubic.b (i x)) (Cubic.a (i x)))) := by
    apply (((Fast.num 2).mul (u.cSize s)).mul ((u.cB s).mul (u.cA s))).congr
    intro x; simp only [Addresses,Fintype.card_prod,Fintype.card_fin]
  have dd : Fast Γ (fun x => Cubic.d (i x)) := (Fast.num 4096).mul u.cScale
  have m : Small Γ (fun x => Cubic.M (i x)) := sm.mono fun x => (Cubic.resources (fit x)).1.sites
  have t : Small Γ (fun x => Cubic.d (i x)*Cubic.L (i x)) :=
    sm.mono fun x => (Cubic.run_scale (fit x)).1
  have sh : Small Γ (fun x => Fintype.card (Addresses (Cubic.v (i x)) (Cubic.b (i x)) (Cubic.a (i x)))) :=
    ((Small.num 2).mul (sm.pow 5)).mono fun x => (Cubic.resources (fit x)).1.random
  have z := (u.tableSize s).headCount dd u.cLength (u.cK s) h m t sh
  unfold Cubic.X
  exact z

lemma Fast.pK (u : Fast Γ i) (s : Small Γ i) : Fast Γ (fun x => Packed.U (i x)) :=
  ((Fast.num (2^626)).mul (u.pow 9)).mul ((u.bn s).pow 2)
lemma Fast.pF (u : Fast Γ i) (s : Small Γ i) : Fast Γ (fun x => Packed.F (i x)) :=
  ((Fast.num (2^628)).mul (u.pow 5)).mul (u.bn s)
lemma Fast.pD (u : Fast Γ i) (s : Small Γ i) :
    Fast Γ (fun x => Fintype.card (Packed.Rows (i x))) := by
  have q := (Fast.num 2).mul (u.bv s)
  have a := (Fast.num (2^20)).mul (u.bn s)
  apply (((u.ix s).labels (u.ixSmall s)).add ((u.pF s).mul (q.mul a))).congr
  intro x; simp only [Packed.Rows,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; rfl
lemma Fast.pHeader (u : Fast Γ i) (s : Small Γ i) (sl : Small Γ L)
    (fit : ∀ x, Packed.Fits Packed.constant (L x) (i x)) :
    Fast Γ (fun x => Fintype.card (Packed.X (i x))) := by
  have j := ((((Fast.num 504).mul u).add (.num 40)).add ((Fast.num 4).mul u.cnf))
  have sj : Small Γ (fun x => Bank.j (i x)) := by
    have hc : Small Γ (fun x => CNF.width (i x)) := u.bits.mono
      fun x => by unfold CNF.width width; split <;> omega
    exact (((Small.num 504).mul s).add (.num 40)).add ((Small.num 4).mul hc)
  have h : Fast Γ (fun x => Fintype.card (Packed.Address (i x))) := by
    apply ((u.pF s).mul ((Fast.num 3).power ((Fast.num 2).mul j) ((Small.num 2).mul sj))).congr
    intro x
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rfl
  have z := (Fast.num 1024).mul u
  have d : Fast Γ (fun x => Packed.D (i x)) := (Fast.num 4096).mul ((Fast.num 2).power (z.log.add (.num 1)) z.bits)
  have m : Small Γ (fun x => Packed.M (i x)) :=
    ((Small.num 2).mul sl).mono fun x => (Packed.run_scale (fit x)).2.2.2.2.2.2
  have ll : Fast Γ (fun x => Packed.L (i x)) := (Fast.num 1008).mul u
  have t : Small Γ (fun x => Packed.D (i x)*Packed.L (i x)) :=
    (((Small.num 2).mul sl).pow 2).mono fun x => (Packed.run_scale (fit x)).2.2.2.2.2.1
  have sh : Small Γ (fun x => Fintype.card (Packed.Address (i x))) :=
    (m.pow 5).mono fun x => Packed.address (fit x).1
  have hh := (u.satSize s).headCount d ll (u.pK s) h m t sh
  unfold Packed.X
  exact hh
#print axioms Fast.pHeader
#print axioms Fast.cHeader
end
end PriceTime
