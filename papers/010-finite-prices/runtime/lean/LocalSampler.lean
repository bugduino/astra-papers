import Emit
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
abbrev LocalToss := Toss sims
abbrev localCoins := coins tableIn sims
abbrev points (x : LocalToss) := Fixed.Domain (Cubic.index x.1.n) x.1.n
abbrev localInput := query localCoins points

theorem pointCount : Domain localCoins points := by
  have he (x : LocalToss) : Radix.size (points x) = x.1.n :=
    (rsize _).trans (Fixed.dimension (Cubic.index_spec x.1.large).1)
  obtain ⟨hn,sn,_⟩ := pairFast TableJob.n TableJob.b
  refine ⟨(hn.put Sigma.fst (fun x : LocalToss => x.2.val)).congr (fun _ => (he _).symm),
    (sn.put Sigma.fst (fun x : LocalToss => x.2.val)).mono (fun x => (he x).le),?_⟩
  intro x; rw [he]; exact lt_of_lt_of_le (Nat.mul_pos (by decide) (Cubic.mp _)) x.1.large

def localOutput (x : LocalToss) : points x → ℤ :=
  Fixed.generate (Cubic.index x.1.n) x.1.n x.1.b x.2

theorem wholeLocal : Emits localCoins localOutput := by
  apply emit pointCount
  unfold localOutput Fixed.generate
  dsimp only
  let f (x : Query points) := x.1.1
  let e := Ext.query localCoins points
  have base : Ext tableIn localCoins Sigma.fst :=
    ⟨fun h => h.put Sigma.fst (fun x : LocalToss => x.2.val),
      fun h => h.put Sigma.fst (fun x : LocalToss => x.2.val)⟩
  have q : Ext tableIn localInput f := base.comp e
  have h := pairFast TableJob.n TableJob.b
  have hn := h.1
  have sn := h.2.1
  have hb := h.2.2.1
  have sb := h.2.2.2
  let live (x : TableJob) : Nonempty (sims x) := Astra.Finite.seeds (Fixed.Bits (Cubic.index x.n)) (Fixed.Labels (Cubic.index x.n)) (depthCap (Fixed.Domain (Cubic.index x.n) x.n) x.b) (Fixed.d (Cubic.index x.n))
  let sample (x : LocalToss) := decode (live x.1) (Radix.enum (sims x.1)).symm x.2
  have z := e.fast (localTickets.read live)
  have fit (x : Query points) : Fixed.fit (Cubic.index (f x).n) (f x).n :=
    (Cubic.index_spec (f x).large).1
  have ans := localEval (Γ:=localInput) (i:=fun x => Cubic.index x.1.1.n) (N:=fun x => x.1.1.n) (B:=fun x => x.1.1.b) (j:=fun x => x.2) (z:=fun x => sample x.1)
    (q.fast (hn.table sn)) (q.small sn.table) (q.fast hn) (q.small sn)
    (q.fast hb) (q.small sb) fit z pointCount.input
  exact ans

/-- This conclusion names both the integer implementation and the real price law. -/
theorem localLaw :
    ∃ w : Writer, (∀ x : LocalToss, w.len.run [x.2.val,x.1.n,x.1.b] = x.1.n) ∧
      (∀ (x : LocalToss) (j : points x),
        (w.run [x.2.val,x.1.n,x.1.b] (Radix.key _ j) : ℝ) =
          Fixed.roll (Cubic.index x.1.n) x.1.n x.1.b x.2 j) ∧
      ∃ p, Poly p ∧ ∀ x : LocalToss, w.cost [x.2.val,x.1.n,x.1.b] ≤ p (x.1.n + x.1.b) := by
  obtain ⟨w,hw,hv,ht⟩ := wholeLocal
  refine ⟨w,?_,?_,ht⟩
  · intro x
    exact (hw x).trans ((rsize _).trans (Fixed.dimension (Cubic.index_spec x.1.large).1))
  · intro x j
    exact (congrArg (fun z : ℤ => (z:ℝ)) (hv x j)).trans (Fixed.generate_eq _ _ _ _ _)
#print axioms wholeLocal
#print axioms localLaw
end
end PriceTime
