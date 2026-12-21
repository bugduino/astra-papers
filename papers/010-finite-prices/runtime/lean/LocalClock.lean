import GroupClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000

variable {α : Type} {Γ : Ctx α} {i N B : α → ℕ}
lemma Fixed_m (p : Fast Γ i) (s : Small Γ i) (m : Small Γ (fun x => Fixed.M (i x))) :
    Domain Γ (fun x => Fixed.Bits (i x)) ∧ Domain Γ (fun x => Fixed.Labels (i x)) ∧
    Small Γ (fun x => 2^(84*i x)) := by
  have b : Small Γ (fun x => 2^(84*i x)) := by
    apply m.mono
    intro x; unfold Fixed.M Fixed.dist
    exact (Nat.le_mul_of_pos_right _ (show 0 < Fixed.units from Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  haveI : Nonempty (Fin Fixed.boxes) := ⟨⟨0,by unfold Fixed.boxes Fixed.pieces Fixed.units; positivity⟩⟩
  have dn := nodes p s b
  exact ⟨dn.prod (Domain.fixed _ Fixed.Segment),
    (Domain.fixed _ (Fin 10)).prod (dn.prod (Domain.fixed _ (Fin Fixed.boxes))), b⟩

lemma localEval {j : ∀ x, Fixed.Domain (i x) (N x)}
    {z : ∀ x, Fixed.Sims (i x) (N x) (B x)}
    (p : Fast Γ i) (s : Small Γ i) (n : Fast Γ N) (sn : Small Γ N)
    (b : Fast Γ B) (sb : Small Γ B) (fit : ∀ x, Fixed.fit (i x) (N x))
    (h : Fast Γ (fun x => Radix.key _ (z x))) (k : Fast Γ (fun x => Radix.key _ (j x))) :
    Signed Γ (fun x =>
      integerEval (Fixed.primary (i x) (N x)) (z x) (groupInts (Fixed.fixed (i x)))
        (chargeInt (Fixed.field (i x) (N x)) ((Fixed.instanceData (i x)).report (z x).1.2)
          (lockSize (Fixed.Domain (i x) (N x)) (Fixed.Labels (i x)) 1
            (grid (depthCap (Fixed.Domain (i x) (N x)) (B x))) (Fixed.d (i x)))) (j x)) := by
  have m : Small Γ (fun x => Fixed.M (i x)) := sn.mono fun x => (Fixed.room (fit x)).2.1
  obtain ⟨dm,dq,sz⟩ := Fixed_m p s m
  have dp := dq.prod (Domain.fixed _ (Fin 15))
  let t (x : α) := 8*(depthCap (Fixed.Domain (i x) (N x)) (B x)+1)
  have hc : Fast Γ (fun x => Fintype.card (Fixed.Domain (i x) (N x))) :=
    n.congr fun x => (Fixed.dimension (fit x)).symm
  have hs : Small Γ (fun x => Fintype.card (Fixed.Domain (i x) (N x))) :=
    sn.mono fun x => (Fixed.dimension (fit x)).le
  have ht : Fast Γ t := hc.tw' b
  have st : Small Γ t := hs.tw' sb
  have hd : Fast Γ (fun x => Fixed.d (i x)) := (Fast.num (2^131)).mul (p.dist s)
  have sd := m.mono (b:=fun x => Fixed.d (i x)) fun _ => Fixed.step_bound _
  have pd (x : α) : 0 < Fixed.d (i x) := Nat.mul_pos (Nat.two_pow_pos _) (Fixed.pos _)
  have r : RowTime Γ (fun x => groupInts (Fixed.fixed (i x))) := by
    intro β Δ g e; exact fixedRows p s sz e
  have site : Hit Γ (fun x => Fixed.primary (i x) (N x)) j := by
    intro β Δ g e l hl
    apply (hl.eq (e.fast k)).iff
    intro y
    rw [←(Radix.inj (Fixed.Domain (i (g y)) (N (g y)))).eq_iff]
    simp only [Fixed.primary,keyInl]
  have pin : Hit Γ (fun x => Fixed.field (i x) (N x)) j := by
    intro β Δ g e l hl
    apply (((e.fast dm.length).add hl).eq (e.fast k)).iff
    intro y
    rw [←(Radix.inj (Fixed.Domain (i (g y)) (N (g y)))).eq_iff]
    simp only [Fixed.field,keyInl,keyInr]
  have c := hc.lock (p.labels s) (.num 1) ((Fast.num 2).power ht st) hd sd
  have f := fields (u:=t) (d:=fun x => Fixed.d (i x)) (v:=z) h dm dq ht st hd sd
  refine eval (u:=t) (v:=z) (d:=fun x => Fixed.d (i x)) (j:=j) h dm dq ht st hd sd pd site
    r (pins dp pin c ?_)
  intro β Δ g e l hl
  apply groupReport (G:=fun y => Fixed.fixed (i (g y))) (v:=fun y => (z (g y)).1.2) (j:=l)
    (dm.extend e) _ (e.fast f.signs) hl
  intro γ Ξ a w; exact r (e.comp w)

#print axioms localEval
end
end PriceTime
