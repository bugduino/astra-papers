import FlagTransfer
import Outputs
namespace Astra.Finite
noncomputable section
open Classical Finset CNF Cert
variable {I Q X : Type} [Fintype I] [Fintype Q] {P : Pred X}
    {L : ℕ}

def groupCost := 15 + (15 + 16384*work 15)

lemma sum_cost (S : Finset I) (f : I → Cert.Wire X) (cap : S.card ≤ 16384)
    (h : ∀ x e, P x e → ∀ i, Knows (f i) x e) :
    Proves P (Cert.Known 15 (fun x => ((S.filter fun i => f i x).card : ℤ))) groupCost := by
  let w := 15
  have he : (fun x => ((S.filter fun i => f i x).card : ℤ)) =
      (fun x => ∑ i ∈ S, (1:ℤ)*valBit (f i x)) := by
    funext x
    simp [valBit,← sum_filter]
  rw [he]
  have h0 := digit_const (P:=P) w 0
  have hh (x : X) (e : State X) (hx : Both P (Cert.Known w (fun _ => 0)) x e)
      (j : I) (_ : j ∈ S) : Cert.Known w (fun x => valBit (f j x)) x e := by
    intro i hi
    cases i with
    | zero =>
      have he : (fun x => digitAt 0 (valBit (f j x))) = f j := by
        funext y
        cases f j y <;> decide
      rw [he]
      exact h x e hx.1 j
    | succ i =>
      have he : (fun x => digitAt (i+1) (valBit (f j x))) = fun _ => digitAt (i+1) 0 := by
        funext y
        cases f j y <;> rfl
      rw [he]
      exact hx.2 _ hi
  exact (h0.keep.next (weighted S (fun j x => valBit (f j x)) (fun _ => 1) hh)).weaken
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _) _)

def binWire (G : Groups I Q) (x : I → Bool) (j : Q × Fin 15) :=
  digitAt j.2.val (sumBits G x j.1)

theorem report_groups (G : Groups I Q) (cap : ∀ j, (G j).card ≤ 16384) :
    Proves (Inputs I) (Signal (binWire G)) (Fintype.card Q*groupCost) := by
  have hp := parallel _ fun j : Q => sum_cost (G j) input (cap j)
    (P:=Inputs I) (fun _ _ h i => h i)
  exact hp.post (fun x e _ h i => h i.1 _ i.2.isLt)

lemma bin_agree (G : Groups I Q) (cap : ∀ j, (G j).card ≤ 16384) (x y) :
    binWire G x = binWire G y ↔ (groupData G cap).report x = (groupData G cap).report y := by
  have small (z) (j) : sumBits G z j < 2^15 :=
    (card_filter_le _ _).trans_lt ((cap j).trans_lt (by decide))
  constructor
  · intro eq
    have same (j) : sumBits G x j = sumBits G y j := by
      have hh := low_inj (w:=15) (Int.natCast_nonneg (sumBits G x j))
        (Int.natCast_nonneg (sumBits G y j)) (by exact_mod_cast small x j)
        (by exact_mod_cast small y j) (fun i hi => congrFun eq (j,⟨i,hi⟩))
      exact_mod_cast hh
    funext i
    simp only [groupData,same]
  · intro eq
    funext i
    rw [binWire,binWire,pack_inj (small x i.1) (small y i.1) (funext fun j => congrFun eq (i.1,j))]

theorem flag_groups (G : Groups I Q) (cap : ∀ j, (G j).card ≤ 16384)
    (hp : 0 < L)
    (hn : Fintype.card I + 3*(Fintype.card Q*groupCost + Fintype.card (Q × Fin 15)) ≤ 4*L)
    (hl : need L (Fintype.card Q*groupCost + Fintype.card (Q × Fin 15)) ≤ L) :
    Nonempty (FiberMap I (Fin (5*L+1)) (Fix L) (Q × Fin 15 → Bool)
      (flagged L) (groupData G cap).report) :=
  cert_transfer _ _ (report_groups G cap) (bin_agree G cap) hp hn hl

#print axioms flag_groups
end
end Astra.Finite
