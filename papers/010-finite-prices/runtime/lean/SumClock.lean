import LocalSampler
import ViewClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {A B : α → Type} [∀ x, Radix (A x)] [∀ x, Radix (B x)]

theorem Domain.plus (h : Domain Γ A) (s : Domain Γ B) :
    Domain Γ (fun x => A x ⊕ B x) :=
  ⟨h.length.add s.length,h.bound.add s.bound,fun x => Nat.add_pos_left (h.pos x) _⟩

def takeKey (A : Type) [Radix A] (h : 0 < Radix.size A) (n : ℕ) : A :=
  (@Radix.code A _).symm ⟨n % Radix.size A,Nat.mod_lt _ h⟩
lemma takeKey_id {A : Type} [Radix A] (h : 0 < Radix.size A) (z : A) :
    takeKey A h (Radix.key _ z) = z := by
  apply (@Radix.code A _).injective
  simp [takeKey,Radix.key,Fin.ext_iff,Nat.mod_eq_of_lt (Radix.code z).isLt]

theorem casesTime (h : Domain Γ A) (s : Domain Γ B)
    (z : ∀ x, A x ⊕ B x) (hz : Fast Γ (fun x => Radix.key _ (z x)))
    (f : ∀ x, A x ⊕ B x → ℕ)
    (hl : ∀ i : ∀ x, A x, Fast Γ (fun x => Radix.key _ (i x)) → Fast Γ (fun x => f x (.inl (i x))))
    (hr : ∀ i : ∀ x, B x, Fast Γ (fun x => Radix.key _ (i x)) → Fast Γ (fun x => f x (.inr (i x)))) :
    Fast Γ (fun x => f x (z x)) := by
  let l (x : α) := takeKey _ (h.pos x) (Radix.key _ (z x))
  let r (x : α) := takeKey _ (s.pos x) (Radix.key _ (z x) - Radix.size (A x))
  have p := hl l (by apply (hz.mod h.length).congr; intro x; simp [Radix.key,l,takeKey])
  have q := hr r (by apply ((hz.sub h.length).mod s.length).congr; intro x; simp [Radix.key,r,takeKey])
  apply ((hz.lt h.length).select p q).congr
  intro x; unfold l r
  cases z x with
  | inl a => simp only [keyInl, if_pos (show Radix.key _ a < Radix.size (A x) from
      (Radix.code a).isLt),takeKey_id]
  | inr b => simp [keyInr,takeKey_id]

lemma numKey {A : Type} [Radix A] [Fintype A] {n : ℕ} (h : Fintype.card A = n) (i : Fin n) :
    Radix.key _ ((Radix.numbering h).symm i) = i.val :=
  congrArg Fin.val ((Radix.numbering h).apply_symm_apply i)

lemma moveRow {m i : ℕ} (e : Fixed.Bits i ≃ Fin m) (r : Fixed.Labels i) (j : Fin m) :
    groupInts (Fixed.relabeled e) r j = groupInts (Fixed.fixed i) r (e.symm j) := by
  have u : j ∈ Fixed.relabeled e r ↔ e.symm j ∈ Fixed.fixed i r := by
    simp only [Fixed.relabeled,reindex,mem_image]
    exact ⟨fun ⟨a,ha,he⟩ => he ▸ (by simpa using ha : e.symm (e a) ∈ Fixed.fixed i r),
      fun z => ⟨_,z,e.apply_symm_apply j⟩⟩
  by_cases v : e.symm j ∈ Fixed.fixed i r <;> simp only [groupInts,u,v,if_true,if_false]

theorem relabeledRows {i m : α → ℕ} (h : ∀ x, Fintype.card (Fixed.Bits (i x)) = m x)
    (p : Fast Γ i) (s : Small Γ i) (b : Small Γ (fun x => 2^(84*i x))) :
    RowTime Γ (fun x => groupInts (Fixed.relabeled (Radix.numbering (h x)))) := by
  intro β Δ g e r hr j hj
  apply (fixedRows p s b e r hr (fun y => (Radix.numbering (h (g y))).symm (j y))
    (hj.congr fun y => (numKey _ _).symm)).congr
  exact fun _ => (moveRow ..).symm

end
end PriceTime
