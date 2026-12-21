import MemberClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {l k h a n : α → ℕ}
open Astra.Cert Astra.Cert.Ternary

variable {A : α → Type} [∀ x, Fintype (A x)] [∀ x, Radix (A x)]
lemma sumInverse {A : Type} [Fintype A] [Radix A] (S : Finset A) (z : A) (hz : z ∈ S) :
    (∑ i, if i ∈ S ∧ indexAt (Radix.key _) S i = indexAt (Radix.key _) S z
      then Radix.key A i else 0) = Radix.key A z := by
  rw [sum_eq_single z]
  · simp [hz]
  · intro j _ hj
    apply if_neg
    rintro ⟨h,e⟩
    have eq : (ordinal _ (Radix.inj A) S) ⟨j,h⟩ =
      (ordinal _ (Radix.inj A) S) ⟨z,hz⟩ := Fin.ext e
    exact hj (congrArg Subtype.val ((ordinal _ (Radix.inj A) S).injective eq))
  · simp

theorem LiveSet.inverse {S : ∀ x, Finset (A x)} (v : LiveSet Γ S) (d : Domain Γ A)
    (z : ∀ x, A x) (hz : ∀ x, z x ∈ S x)
    (u : Fast Γ (fun x => indexAt (Radix.key _) (S x) (z x))) :
    Fast Γ (fun x => Radix.key _ (z x)) := by
  refine Fast.congr (d.natSum (fun x i => if i ∈ S x ∧ indexAt (Radix.key _) (S x) i =
    indexAt (Radix.key _) (S x) (z x) then Radix.key _ i else 0) ?_) (fun x => sumInverse _ _ (hz x))
  intro β Δ g e i r
  have t := (v e i r).and (((v.extend e).rank (i:=i) (d.extend e) r).eq (e.fast u))
  apply (t.select r (.num 0)).congr
  intro y; split <;> rename_i hh <;> simp [hh]

def chars {n : ℕ} (S : Finset (Fin n)) : Bits n := fun i => decide (i ∈ S)
def masks (n : ℕ) : Radix (Finset (Fin n)) :=
  let p : Finset (Fin n) ≃ Bits n :=
    ⟨chars,fun v => univ.filter (fun j => v j),by intro S; ext; simp [chars],
      by intro v; funext j; simp [chars]⟩
  ⟨Radix.size (Bits n),p.trans Radix.code⟩
attribute [local instance] masks

lemma maskDomain (d : Domain Γ (fun x => Fin (n x))) (s : Small Γ (fun x => 2^n x)) :
    Domain Γ (fun x => Finset (Fin (n x))) := by
  have eq (x) : Radix.size (Finset (Fin (n x))) = 2^n x := (arrSize _ _).trans rfl
  exact ⟨((Fast.num 2).power d.length d.bound).congr (fun _ => (eq _).symm),
    s.mono (fun _ => (eq _).le),by intro x; rw [eq]; exact Nat.two_pow_pos _⟩

lemma maskLive (d : Domain Γ (fun x => Fin (n x))) (S : ∀ x, Finset (Fin (n x)))
    (f : Fast Γ (fun x => Radix.key _ (S x))) : LiveSet Γ S := by
  intro β Δ g e i k
  have b := Fast.entry (v:=fun y => chars (S (g y))) (i:=i) (e.fast f) k
    (e.fast d.length) (e.small d.bound) (.num 2)
  exact (b.eq (.num (Radix.key _ true))).iff fun _ =>
    (Radix.inj Bool).eq_iff.trans (by simp [chars])

lemma maskPool (d : Domain Γ (fun x => Fin (n x))) (u : Fast Γ h) :
    LiveSet Γ (fun x => (univ : Finset (Fin (n x))).powersetCard (h x)) := by
  intro β Δ g e S s
  exact (((maskLive (d.extend e) S s).count (d.extend e)).eq (e.fast u)).iff fun _ => by
    simp [mem_powersetCard]

end
end PriceTime
