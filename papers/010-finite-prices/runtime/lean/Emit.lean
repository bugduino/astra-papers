import LocalClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
variable {α : Type} {Γ : Ctx α} {A : α → Type} [∀ x, Radix (A x)]
abbrev Query (A : α → Type) := (x : α) × A x
def query (Γ : Ctx α) (A : α → Type) [∀ x, Radix (A x)] : Ctx (Query A) :=
  put Γ Sigma.fst (fun x => Radix.key _ x.2)
theorem Ext.query (Γ : Ctx α) (A : α → Type) [∀ x, Radix (A x)] :
    Ext Γ (PriceTime.query Γ A) Sigma.fst :=
  ⟨fun h => h.put Sigma.fst _,fun h => h.put Sigma.fst _⟩
theorem Domain.input (d : Domain Γ A) :
    Fast (query Γ A) (fun z => Radix.key _ z.2) := by
  apply Fast.arg 0 (fun _ => rfl)
  exact ((Ext.query Γ A).small d.bound).widths.mono fun z =>
    Nat.succ_le_succ (Nat.log_mono_right ((Radix.code z.2).isLt.le))

/-- The output is a list of signed integers in increasing radix order. -/
structure Writer where
  len : Code
  pos : Code
  neg : Code
def Writer.run (w : Writer) (v : List ℕ) (j : ℕ) : ℤ :=
  (w.pos.run (j::v) : ℤ) - w.neg.run (j::v)
def Writer.cost (w : Writer) (v : List ℕ) :=
  w.len.time v + ∑ j ∈ range (w.len.run v),
    (w.pos.time (j::v) + w.neg.time (j::v) +
      (width (w.len.run v) + width (w.pos.run (j::v)) + width (w.neg.run (j::v)) + 1)^2)

def Emits (Γ : Ctx α) {A : α → Type} [∀ x, Radix (A x)] (v : ∀ x, A x → ℤ) :=
  ∃ w : Writer, (∀ x, w.len.run (Γ.args x) = Radix.size (A x)) ∧
    (∀ x j, w.run (Γ.args x) (Radix.key _ j) = v x j) ∧ Small Γ (fun x => w.cost (Γ.args x))

lemma emit (d : Domain Γ A) (v : ∀ x, A x → ℤ)
    (h : Signed (query Γ A) (fun z => v z.1 z.2)) : Emits Γ v := by
  obtain ⟨p,q,⟨a,ha,ta,wa⟩,⟨b,hb,tb,wb⟩,hv⟩ := h
  obtain ⟨r,er,tr,wr⟩ := d.length
  refine ⟨⟨r,a,b⟩,er,?_,?_⟩
  · intro x j
    exact (congrArg₂ (fun m n : ℕ => (m:ℤ)-n) (ha ⟨x,j⟩) (hb ⟨x,j⟩)).trans (hv ⟨x,j⟩)
  · let c (x : α) (j : ℕ) :=
      a.time (j::Γ.args x) + b.time (j::Γ.args x) +
        (width (Radix.size (A x)) + width (a.run (j::Γ.args x)) + width (b.run (j::Γ.args x)) + 1)^2
    have sz : Small (query Γ A) (fun z => c z.1 (Radix.key _ z.2)) := by
      have ua : Small (query Γ A) (fun z => width (a.run ((query Γ A).args z))) := by
        simp only [ha]; exact wa
      have ub : Small (query Γ A) (fun z => width (b.run ((query Γ A).args z))) := by
        simp only [hb]; exact wb
      exact (ta.add tb).add ((((((Ext.query Γ A).small wr).add ua).add ub).add (.num 1)).pow 2)
    obtain ⟨f,hf,cf⟩ := sz
    have sm : Small Γ (fun x => f (Γ.size x)) := ⟨_,hf,fun _ => le_rfl⟩
    apply (tr.add (d.bound.mul sm)).mono
    intro x; simp only [Writer.cost,er]
    apply Nat.add_le_add_left
    change ∑ j ∈ range (Radix.size (A x)), c x j ≤ _
    have e (j) (hj : j ∈ range (Radix.size (A x))) : c x j ≤ f (Γ.size x) := by
      have hh := cf ⟨x,(@Radix.code (A x) _).symm ⟨j,mem_range.mp hj⟩⟩
      change c x ((@Radix.code (A x) _) ((@Radix.code (A x) _).symm ⟨j,mem_range.mp hj⟩)).val ≤ f (Γ.size x) at hh
      rw [Equiv.apply_symm_apply] at hh
      exact hh
    exact (sum_le_card_nsmul _ _ _ e).trans (by rw [card_range,smul_eq_mul])

#print axioms emit
end
end PriceTime
