import PairLogic

/-! Equality for coordinates, products and finite arrays. -/
namespace Hazard.Machine
open Cell

variable {I J : Type} {t : Task I} {s : Task J} {A B : I → Type}
    {e : ∀ i, A i → Cell} {d : ∀ i, B i → Cell} {m : I → ℕ}

def Checks (t : Task I) {A : I → Type} [∀ i, DecidableEq (A i)] (e : ∀ i, A i → Cell) :=
  ∀ {J : Type} {s : Task J} (a : Access s t) (x y : ∀ j, A (a j)),
    Runs s (fun j => e (a j) (x j)) → Runs s (fun j => e (a j) (y j)) →
    Runs s (fun j => Cell.flag (decide (x j = y j)))

def prod {A B : Type} (e : A → Cell) (d : B → Cell) (z : A × B) := Cell.pair (e z.1) (d z.2)
def vector {m : ℕ} {A : Type} (e : A → Cell) (p : Fin m → A) := array (fun j => e (p j))
def index {m : ℕ} (x : Fin m) := num x.val

theorem Checks.index (h : Fits t m) : Checks t (fun i => Machine.index (m:=m i)) := by
  intro J s a x y u v
  have P : Count s (fun j => (x j).val) := ⟨u,(h.pull a).mono fun _ => (x _).isLt.le⟩
  have Q : Count s (fun j => (y j).val) := ⟨v,(h.pull a).mono fun _ => (y _).isLt.le⟩
  exact (P.eq Q).cast (fun _ => by simp [Fin.ext_iff])

variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]

theorem Checks.pull (h : Checks t e) (a : Access s t) : Checks s (fun j => e (a j)) :=
  fun x => h (a.comp x)

theorem Checks.product (h : Checks t e) (k : Checks t d) :
    Checks t (fun i => prod (e i) (d i)) := by
  intro J s a x y u v
  have P := h a (fun j => (x j).1) (fun j => (y j).1) u.fst v.fst
  have Q := k a (fun j => (x j).2) (fun j => (y j).2) u.snd v.snd
  exact (P.and Q).cast (fun _ => by simp [Prod.ext_iff])

theorem Checks.vector (h : Checks t e) (len : Count t m) :
    Checks t (fun i => Machine.vector (m:=m i) (e i)) := by
  intro J s a x y u v
  have L := len.pull a
  let p (j : J) (z : Fin (m (a j))) := decide (x j z = y j z)
  have H : Runs s (fun j => Cell.flag ((List.finRange (m (a j))).all (p j))) := by
    apply Runs.all p (Runs.range L) (by simpa using L.bound)
    intro K r b z _ w
    have q : Count r (fun i => (z i).val) := ⟨w,(L.bound.pull b).mono fun i => (z i).isLt.le⟩
    exact h (a.comp b) (fun k => x (b k) (z k)) (fun k => y (b k) (z k))
      ((u.pull b).atIndex (f:=fun i j => e (a (b i)) (x (b i) j)) (j:=z) q)
      ((v.pull b).atIndex (f:=fun i j => e (a (b i)) (y (b i) j)) (j:=z) q)
  exact H.cast fun j => congrArg Cell.flag (Bool.eq_iff_iff.mpr (by simp [p,funext_iff]))

#print axioms Checks.vector

end Hazard.Machine
