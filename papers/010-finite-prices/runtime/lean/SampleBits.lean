import Signed
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α β : Type} {Γ : Ctx α} {Δ : Ctx β} {g : β → α}
  {I D : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (D x)]
  {u d : α → ℕ} {v : ∀ x, Sample (I x) (D x) (2^u x) (d x)}

lemma arrSize (A B : Type) [a : Radix A] [b : Radix B] : Radix.size (A → B) = b.size ^ a.size := by
  have h := vecSize (fun _ => b.size) a.size (fun _ => B) (fun _ => b) (fun _ => rfl)
  simp only [factors,prod_const,card_range] at h
  exact h

lemma prodSize (A B : Type) [a : Radix A] [b : Radix B] :
    Radix.size (A × B) = a.size * b.size := rfl
lemma finSize (n : ℕ) : Radix.size (Fin n) = n := rfl
lemma boolSize : Radix.size Bool = 2 := rfl

structure Fields (Γ : Ctx α) (v : ∀ x, Sample (I x) (D x) (2^u x) (d x)) : Prop where
  route : Fast Γ (fun x => Radix.key _ (v x).1.1)
  signs : Fast Γ (fun x => Radix.key _ (v x).1.2)
  base : Fast Γ (fun x => Radix.key _ (v x).2.1)
  amps : Fast Γ (fun x => Radix.key _ (v x).2.2.1)
  noise : Fast Γ (fun x => Radix.key _ (v x).2.2.2)

lemma fields (h : Fast Γ (fun x => Radix.key _ (v x))) (m : Domain Γ I) (q : Domain Γ D)
    (ht : Fast Γ u) (st : Small Γ u) (hd : Fast Γ d) (sd : Small Γ d) : Fields Γ v := by
  have t := (Fast.num 2).power ht st
  have n : Fast Γ (fun x => Radix.size (I x → Fin (2^u x))) := by
    simp only [arrSize,finSize]
    exact t.power m.length m.bound
  have b : Fast Γ (fun x => Radix.size (I x → Bool)) := by
    simp only [arrSize,boolSize]
    exact (Fast.num 2).power m.length m.bound
  have a : Fast Γ (fun x => Radix.size (Amps (2^u x) (d x))) :=
    (ht.ampWidth hd st sd).congr fun x => ((rsize _).trans (ampLaw _ _)).symm
  have r : Fast Γ (fun x => Radix.size (BaseDraw (D x) (2^u x) (d x))) := by
    simp only [BaseDraw,arrSize,finSize,U,tsub_zero]
    exact (t.mul ((((Fast.num 4).mul t).power hd sd).mul ((Fast.num 8).mul t))).power q.length q.bound
  have p := Fast.parts (v:=v) h (r.mul (a.mul n))
  have p1 := Fast.parts (v:=fun x => (v x).1) p.1 b
  have p2 := Fast.parts (v:=fun x => (v x).2) p.2 (a.mul n)
  have p3 := Fast.parts (v:=fun x => (v x).2.2) p2.2 n
  exact ⟨p1.1,p1.2,p2.1,p3.1,p3.2⟩

#print axioms fields
end
end PriceTime
