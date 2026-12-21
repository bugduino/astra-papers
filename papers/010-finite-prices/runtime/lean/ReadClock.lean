import Digits
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

lemma atKey {A B : Type} [a : Radix A] [b : Radix B] (f : A → B) (i : A) :
    Radix.key _ f / b.size^(a.size-(Radix.key _ i + 1)) % b.size = Radix.key _ (f i) := by
  let g (j : Fin a.size) := f (a.code.symm j)
  have e := digit (fun _ => b.size) a.size (fun _ => B) (fun _ => b) (fun _ => rfl) g (a.code i)
  have q : g (a.code i) = f i := by simp [g]
  rw [q] at e
  simp only [factors,prod_const,card_range] at e
  exact e

def radixAt (T j : ℕ) := T*((4*T)^j*(8*T))
lemma ampFactors (t n : ℕ) : factors (radixAt (2^t)) n = 2^ampSize t n := by
  have h : Radix.size (Amps (2^t) n) = factors (radixAt (2^t)) n :=
    vecSize (radixAt (2^t)) n (fun i => Fin (level (2^t) i)) (fun _ => Radix.fin _) fun _ => rfl
  exact h.symm.trans ((rsize _).trans (ampLaw t n))
lemma ampAt {t d : ℕ} (e : Amps (2^t) d) (i : Fin d) :
    Radix.key _ e / 2^ampSize t (d-(i.val+1)) % level (2^t) i = (e i).val := by
  have h := digit (radixAt (2^t)) d (fun j => Fin (level (2^t) j)) (fun _ => Radix.fin _)
    (fun _ => rfl) e i
  rw [ampFactors] at h
  exact h

variable {α : Type} {Γ : Ctx α} {A B : α → Type} [∀ x, Radix (A x)] [∀ x, Radix (B x)]
  {u d : α → ℕ}

lemma Fast.parts {v : ∀ x, A x × B x} (f : Fast Γ (fun x => Radix.key _ (v x)))
    (b : Fast Γ (fun x => Radix.size (B x))) :
    Fast Γ (fun x => Radix.key _ (v x).1) ∧ Fast Γ (fun x => Radix.key _ (v x).2) :=
  ⟨(f.div b).congr fun x => (splitPair (v x)).1, (f.mod b).congr fun x => (splitPair (v x)).2⟩

lemma Fast.entry {v : ∀ x, A x → B x} {i : ∀ x, A x}
    (f : Fast Γ (fun x => Radix.key _ (v x))) (h : Fast Γ (fun x => Radix.key _ (i x)))
    (a : Fast Γ (fun x => Radix.size (A x))) (s : Small Γ (fun x => Radix.size (A x)))
    (b : Fast Γ (fun x => Radix.size (B x))) :
    Fast Γ (fun x => Radix.key _ (v x (i x))) := by
  have p := b.power (a.sub (h.add (.num 1))) (s.mono fun _ => Nat.sub_le ..)
  exact ((f.div p).mod b).congr fun x => atKey (v x) (i x)

lemma Fast.ampWidth (ht : Fast Γ u) (hd : Fast Γ d) (st : Small Γ u) (sd : Small Γ d) :
    Fast Γ (fun x => 2^ampSize (u x) (d x)) := by
  have fa : Fast Γ (fun x => ampSize (u x) (d x)) :=
    (((ht.add ((Fast.num 3).add ht)).mul hd).add
      (((Fast.num 2).add ht).mul ((hd.mul (hd.sub (.num 1))).div (.num 2))))
  apply (Fast.num 2).power fa
  apply (((st.add ((Small.num 3).add st)).mul sd).add
      (((Small.num 2).add st).mul (sd.mul sd))).mono
  intro x; unfold ampSize
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))) _

lemma Fast.amplitudeEntry {v : ∀ x, Amps (2^u x) (d x)} {i : ∀ x, Fin (d x)}
    (f : Fast Γ (fun x => Radix.key _ (v x))) (h : Fast Γ (fun x => (i x).val))
    (ht : Fast Γ u) (hd : Fast Γ d) (st : Small Γ u) (sd : Small Γ d) :
    Fast Γ (fun x => (v x (i x)).val) := by
  have y := hd.sub (h.add (.num 1))
  have sy := sd.mono (b:=fun x => d x - ((i x).val+1)) fun _ => Nat.sub_le ..
  have t := (Fast.num 2).power ht st
  have l := t.mul ((((Fast.num 4).mul t).power y sy).mul ((Fast.num 8).mul t))
  exact ((f.div (ht.ampWidth y st sy)).mod l).congr fun x => ampAt (v x) (i x)

#print axioms Fast.parts
#print axioms Fast.entry
#print axioms Fast.amplitudeEntry
end
end PriceTime
