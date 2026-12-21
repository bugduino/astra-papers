import JointEval
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed
variable {x : ∀ y, Seeds (i y) (o y) (l y) (B y)} {j : ∀ y, Site (l y)}

def pinWord {i o l B : ℕ} (h : Packed.Fits Packed.constant l i)
    (r : Fixed.factor l * Fixed.dist o ≤ l) (x : Seeds i o l B) : CNF.Fix l → Bool :=
  (joint h r x.1).bits (((Packed.canonical h.1).data x.1).report x.2.1.1.2)
    ((Fixed.instanceData o).report x.2.2.1.2)

lemma pinCost (z : Costs Γ i o l B) :
    Fast Γ (fun y => Coupled.mass (Site (l y)) (Rows (i y)) (Fixed.Labels (o y))
      (bound (i y)) 1 (grid (cap (l y) (B y))) (Packed.steps (i y)) (Fixed.d (o y))) := by
  have n : Fast Γ (fun y => Fintype.card (Site (l y))) :=
    (((Fast.num 5).mul z.fl).add (.num 1)).congr fun y => (Fintype.card_fin _).symm
  have g : Fast Γ (fun y => grid (cap (l y) (B y))) := (Fast.num 2).power z.grid z.sg
  have hd : Fast Γ (fun y => Fixed.d (o y)) := (Fast.num (2^131)).mul (z.fp.dist z.sp)
  have sd := z.sm.mono (b:=fun y => Fixed.d (o y)) fun _ => Fixed.step_bound _
  have s : Small Γ (fun y => Packed.steps (i y)) := z.dims.m.bound.mono fun _ => Nat.div_le_self ..
  exact (n.lock z.rows z.bw g (z.dims.m.length.div (.num 8)) s).add
    (n.lock (z.fp.labels z.sp) (.num 1) g hd sd)

lemma auxVal {l : ℕ} (a : CNF.Fix l) :
    (if Radix.key _ a < l then Radix.key _ a else 5*l) =
      (CNF.pins (L:=l) le_rfl a).val := by
  cases a with
  | inl v => rw [keyInl]; exact if_pos v.isLt
  | inr v => rw [keyInr]; exact if_neg (Nat.not_lt.mpr (Nat.le_add_right ..))

theorem combinedTime (z : Costs Γ i o l B) (h : Fast Γ (fun y => Radix.key _ (x y)))
    (k : Fast Γ (fun y => (j y).val))
    (prefixTime : Fast Γ (fun y => Radix.key _ (pinWord (z.fit y) (z.room y) (x y)))) :
    Signed Γ (fun y => coupledEval (joint (z.fit y) (z.room y) (x y).1)
      (Packed.matrix (Packed.canonical (z.fit y).1) (x y).1) (groupInts (Fixed.fixed (o y)))
      (x y).2.1 (x y).2.2 (j y)) := by
  have dl : Domain Γ (fun y => Fin (l y)) := ⟨z.fl,z.sl,fun y => (z.fit y).2.1⟩
  have d : Domain Γ (fun y => CNF.Fix (l y)) := dl.plus (Domain.fixed _ (Fin 1))
  have hit : Hit Γ (fun y => CNF.pins (L:=l y) le_rfl) j := by
    intro β Δ g e r u
    have q := (u.lt (e.fast z.fl)).select u ((Fast.num 5).mul (e.fast z.fl))
    apply (q.eq (e.fast k)).iff
    intro y
    rw [Fin.ext_iff]
    have w := auxVal (r y)
    by_cases b : Radix.key _ (r y) < l (g y) <;> simp only [b,if_true,if_false] at w ⊢ <;> rw [←w]
  have pin := pins (q:=fun y => CNF.pins (L:=l y) le_rfl) (j:=j) (b:=fun y => pinWord (z.fit y) (z.room y) (x y)) d hit (pinCost z)
    (by
      intro β Δ g e r u
      exact Fast.entry (v:=fun y => pinWord (z.fit (g y)) (z.room (g y)) (x (g y))) (i:=r)
        (e.fast prefixTime) u (e.fast d.length) (e.small d.bound) (.num 2))
  exact (pin.add (leftTime (x:=x) (j:=j) z h k)).add (rightTime (x:=x) (j:=j) z h k)
#print axioms combinedTime

end
end PriceTime
