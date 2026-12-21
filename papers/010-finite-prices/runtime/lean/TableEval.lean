import CubePins
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i N B : α → ℕ}
open Astra.Finite.Cubic

lemma tableSteps (p : Fast Γ i) (s : Small Γ i) (z : Table Γ i) :
    Fast Γ (fun x => Cubic.steps (i x)) ∧ Small Γ (fun x => Cubic.steps (i x)) ∧
    ∀ x, 0 < Cubic.steps (i x) := by
  refine ⟨(Fast.num (2^597)).mul ((p.cSize s).pow 3),?_,fun _ =>
    Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (vp _) _)⟩
  have sm : Small Γ (fun x => M (i x)) := z.m.bound
  apply sm.mono
  intro x; unfold M Cubic.steps; omega

lemma costH (z : Table Γ i) : Fast Γ (fun x => H (i x)) := by
  apply ((Fast.num 2).power z.d'.length z.d'.bound).congr
  intro x; unfold H; rw [max_eq_right (Nat.two_pow_pos _)]; rfl

attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Cubic.steps
theorem tableEval {j : ∀ x, J (i x) (N x)} {x : ∀ y, Trials (i y) (N y) (B y)}
    (p : Fast Γ i) (s : Small Γ i) (n : Fast Γ N) (sn : Small Γ N)
    (b : Fast Γ B) (sb : Small Γ B) (fit : ∀ y, 4096*M (i y) ≤ N y)
    (h : Fast Γ (fun y => Radix.key _ (x y))) (k : Fast Γ (fun y => Radix.key _ (j y))) :
    Signed Γ (fun y => Cubic.create (Cubic.canonical (i y)) (fit y) (B y) (x y) (j y)) := by
  have z := Table.make p s sn fit
  have r : Domain Γ (fun y => Cubic.D (i y)) := z.groups.plus z.row
  have hc : Fast Γ (fun y => Fintype.card (J (i y) (N y))) :=
    n.congr fun y => (Cubic.full (fit y)).1.symm
  have hs : Small Γ (fun y => Fintype.card (J (i y) (N y))) :=
    sn.mono fun y => (Cubic.full (fit y)).1.le
  let t (y : α) := 8*(depthCap (J (i y) (N y)) (B y)+1)
  have ht : Fast Γ t := hc.tw' b
  have st : Small Γ t := hs.tw' sb
  obtain ⟨hd,sd,pd⟩ := tableSteps p s z
  have count := (p.tableSize s).raw (p.cD s) ht hd z.m.bound
    (r.bound.mono fun _ => (rsize _).ge) st sd
  have hh := Fast.parts (v:=x) h (by
    apply count.congr
    intro y
    rw [rsize,grid,rawLaw,Fintype.card_fin])
  have f := fields (u:=t) (d:=fun y => Cubic.steps (i y)) (v:=fun y => (x y).2)
    hh.2 z.m r ht st hd sd
  have c := hc.lock (p.cD s) (costH z) ((Fast.num 2).power ht st) hd sd
  have hits : Hit Γ (fun y => ((Cubic.canonical (i y)).ports (fit y) (x y).1).ix) j := Table.siteHit (x:=fun y => (x y).1) (j:=j) fit k
  have pin : Hit Γ (fun y => ((Cubic.canonical (i y)).ports (fit y) (x y).1).q) j := z.pinHit (x:=fun y => (x y).1) (j:=j) fit k
  refine eval (u:=t) (v:=fun y => (x y).2) (d:=fun y => Cubic.steps (i y)) (j:=j)
    hh.2 z.m r ht st hd sd pd hits (z.matrix (x:=fun y => (x y).1) hh.1)
    (pins (z.tags.plus z.output) pin c ?_)
  intro β Δ g e l hl
  exact (z.extend e).pinValues (x:=fun y => (x (g y)).1) (w:=fun y => (x (g y)).2.1.2)
    (fun y => fit (g y)) (e.fast hh.1) (e.fast f.signs) l hl

#print axioms tableEval

end
end PriceTime
