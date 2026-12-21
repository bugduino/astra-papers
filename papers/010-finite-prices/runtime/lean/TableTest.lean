import MemberClock
import TableSampler
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 85000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i N B : α → ℕ}
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Astra.Finite.orderedLines

lemma tailFit {i N : ℕ} (f : 4096*M i ≤ N) : 5*M i + 1 ≤ N - (M i + 2048*M i + Fintype.card (P i)) :=
  by simpa only [Cubic.T,Fintype.card_fin] using (Cubic.full f).2

lemma tailDomain (z : Table Γ i) (n : Fast Γ N) (s : Small Γ N)
    (f : ∀ x, 4096*M (i x) ≤ N x) : Domain Γ (fun x => Cubic.T (i x) (N x)) := by
  have hp : Fast Γ (fun x => Fintype.card (P (i x))) := z.output.length.congr fun _ => rsize _
  refine ⟨n.sub ((z.m.length.add z.tags.length).add hp),s.mono fun _ => Nat.sub_le ..,?_⟩
  intro x; exact (Nat.succ_pos _).trans_le (tailFit (f x))

lemma tableAccept {w : ∀ x, Cubic.J (i x) (N x) → Bool}
    (p : Fast Γ i) (s : Small Γ i) (n : Fast Γ N) (sn : Small Γ N)
    (fit : ∀ x, 4096*M (i x) ≤ N x) (u : Fast Γ (fun x => Radix.key _ (w x))) :
    Test Γ (fun x => accepts (Cubic.canonical (i x)).data (Cubic.extra (fit x)) (w x)) := by
  have z := Table.make p s sn fit
  have dt := tailDomain z n sn fit
  have a := splitWord z.m ((z.tags.plus z.output).plus dt) w u
  have b := splitWord (z.tags.plus z.output) dt (fun x j => w x (.inr j)) a.2
  have c := splitWord z.tags z.output (fun x j => w x (.inr (.inl j))) b.1
  unfold accepts
  apply Test.and
  · exact flagTime (v:=fun x t => w x (.inr (.inr t))) z.m dt (fun x => tailFit (fit x))
      (Read.ofKey (w:=fun x t => w x (.inr (.inr t))) dt b.2)
  have size : Fast Γ (fun x => Radix.size (X (i x))) :=
    (p.cHeader s sn fit).congr fun x => (rsize _).symm
  have pos (x : α) : 0 < Radix.size (X (i x)) := by
    rw [rsize]; exact Fintype.card_pos_iff.mpr (Cubic.inhabitedX _)
  let tag (x : α) (j : Cubic.U (i x)) := w x (.inr (.inl (.inl j)))
  let head (x : α) := takeKey _ (pos x) (Radix.key _ (tag x))
  let v (x : α) (j : I (i x)) := w x (.inl j)
  have hh : Fast Γ (fun x => Radix.key _ (head x)) := by
    apply (c.1.mod size).congr; intro x; simp [head,takeKey,Radix.key,tag]
  have rep : Fast Γ (fun x => Radix.key _ (((Cubic.canonical (i x)).data (head x)).report (v x))) := by
    apply z.output.tabulate _ (.num 2)
    intro β Δ g e j k
    exact (z.extend e).report (x:=fun y => head (g y)) (w:=fun y => v (g y))
      (e.fast hh) (e.fast a.1) j k
  apply ((c.1.lt size).and (c.2.eq rep)).iff
  intro x
  rw [(Radix.inj (P (i x) → Bool)).eq_iff]
  exact inverseTag (pos x) (tag x) (fun y =>
    (fun j => w x (.inr (.inl (.inr j)))) = ((Cubic.canonical (i x)).data y).report (v x))

attribute [local irreducible] Cubic.index Cubic.canonical
theorem testClosed (n : α → ℕ) (i : α → ℕ) (v : ∀ x, Cubic.J (i x) (n x) → Bool)
    (fit : ∀ x, 4096*M (i x) ≤ n x)
    (p : Fast (wordCtx n _ v) i) (s : Small (wordCtx n _ v) i) :
    Test (wordCtx n _ v) (fun x => word (v x) ∈ (Cubic.canonical (i x)).family (fit x)) := by
  let c := wordCtx n _ v
  have sm : Small c n := Small.size _
  have f : Fast c n := Fast.arg 0 (fun _ => rfl) sm.widths
  have hv := supplied (N:=n) (A:=fun x => Cubic.J (i x) (n x)) v (fun x =>
    (rsize (Cubic.J (i x) (n x))).trans (Cubic.full (fit x)).1)
  exact (tableAccept (w:=v) p s f sm fit hv).iff fun x => ((Cubic.resources (fit x)).2.2.2 (v x)).symm

abbrev LargeLen := { n : ℕ // 4096*Cubic.M 0 ≤ n }
abbrev TableWord := (n : LargeLen) × (Cubic.J (Cubic.index n.val) n.val → Bool)
def tableLength (x : TableWord) : ℕ := x.1.val
abbrev tableFamily (x : TableWord) := Cubic.J (Cubic.index x.1.val) x.1.val
abbrev testTable := wordCtx tableLength tableFamily (fun x => x.2)
theorem tableMember : Test testTable (fun x =>
    word x.2 ∈ (Cubic.canonical (Cubic.index x.1.val)).family (Cubic.index_spec x.1.property).1) := by
  have s : Small testTable tableLength := Small.size _
  have n : Fast testTable tableLength := Fast.arg 0 (fun _ => rfl) s.widths
  exact testClosed tableLength (fun x => Cubic.index x.1.val) (fun x => x.2)
    (fun x => (Cubic.index_spec x.1.property).1) (n.table s) s.table
#print axioms tableMember

end
end PriceTime
