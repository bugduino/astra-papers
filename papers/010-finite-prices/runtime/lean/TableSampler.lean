import TableEval
import SelectedSeeds
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
abbrev TableToss := Toss trials
abbrev tableCoins := coins tableIn trials
abbrev cells (x : TableToss) := Cubic.J (Cubic.index x.1.n) x.1.n
abbrev cellInput := query tableCoins cells
theorem cellCount : Domain tableCoins cells := by
  have he (x : TableToss) : Radix.size (cells x) = x.1.n :=
    (rsize _).trans (Cubic.full (Cubic.index_spec x.1.large).1).1
  obtain ⟨hn,sn,_⟩ := pairFast TableJob.n TableJob.b
  refine ⟨(hn.put Sigma.fst (fun x : TableToss => x.2.val)).congr (fun _ => (he _).symm),
    (sn.put Sigma.fst (fun x : TableToss => x.2.val)).mono (fun x => (he x).le),?_⟩
  intro x; rw [he]; exact lt_of_lt_of_le (Nat.mul_pos (by decide) (Cubic.mp _)) x.1.large

def tableOutput (x : TableToss) : cells x → ℤ :=
  Cubic.create (Cubic.canonical (Cubic.index x.1.n)) (Cubic.index_spec x.1.large).1 x.1.b (tableSample x)

theorem wholeTable : Emits tableCoins tableOutput := by
  apply emit cellCount
  let f (x : Query cells) := x.1.1
  let e := Ext.query tableCoins cells
  have base : Ext tableIn tableCoins Sigma.fst :=
    ⟨fun h => h.put Sigma.fst (fun x : TableToss => x.2.val),
      fun h => h.put Sigma.fst (fun x : TableToss => x.2.val)⟩
  have q : Ext tableIn cellInput f := base.comp e
  obtain ⟨hn,sn,hb,sb⟩ := pairFast TableJob.n TableJob.b
  exact tableEval (Γ:=cellInput) (i:=fun x => Cubic.index x.1.1.n)
    (N:=fun x => x.1.1.n) (B:=fun x => x.1.1.b) (j:=fun x => x.2) (x:=fun x => tableSample x.1)
    (q.fast (hn.table sn)) (q.small sn.table) (q.fast hn) (q.small sn)
    (q.fast hb) (q.small sb) (fun x => (Cubic.index_spec x.1.1.large).1)
    (e.fast tableKey) cellCount.input

theorem tableLaw :
    ∃ w : Writer, (∀ x : TableToss, w.len.run [x.2.val,x.1.n,x.1.b] = x.1.n) ∧
      (∀ (x : TableToss) (h : x.1.n ≤ x.1.b) (j : cells x),
        w.run [x.2.val,x.1.n,x.1.b] (Radix.key _ j) =
          Cubic.generate (Cubic.index_spec x.1.large).1 h x.2 j ∧
        (w.run [x.2.val,x.1.n,x.1.b] (Radix.key _ j) : ℝ) =
          Cubic.draw (Cubic.index_spec x.1.large).1 h x.2 j) ∧
      ∃ p, Poly p ∧ ∀ x : TableToss, w.cost [x.2.val,x.1.n,x.1.b] ≤ p (x.1.n + x.1.b) := by
  obtain ⟨w,hw,hv,ht⟩ := wholeTable
  refine ⟨w,?_,?_,ht⟩
  · intro x
    exact (hw x).trans ((rsize _).trans (Cubic.full (Cubic.index_spec x.1.large).1).1)
  · intro x h j
    exact ⟨hv x j,(congrArg (fun z : ℤ => (z:ℝ)) (hv x j)).trans
      (Cubic.generate_eq (Cubic.index_spec x.1.large).1 h x.2 j)⟩
#print axioms tableLaw

end
end PriceTime
