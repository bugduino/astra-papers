import DirectMain

/-! The minimum when only simple undirected inputs are promised. We index
wires by ordered pairs. On a valid input both copies have equal values. -/
noncomputable section
namespace Comparison.Direct
open Finset Filter Real
open scoped Classical
variable {V : Type} [DecidableEq V] {k c s : ℕ} {bo ex : Bool}

def Simple (x : V × V → Bool) :=
  (∀ i, x (i,i) = false) ∧ ∀ i j, x (i,j) = x (j,i)

def SolvesSimple (k c : ℕ) (bo ex : Bool) (C : Circuit (V × V) s) :=
  (bo = true → Boolean C) ∧ ∃ θ : ℝ, ∀ x, Simple x →
    (HasClique k x → θ < C.eval x) ∧
    ((if ex then ¬HasClique k x else Colorable c x) → C.eval x ≤ θ)

theorem SolvesSimple.tests {C : Circuit (V × V) s} (h : SolvesSimple k c bo ex C) (hck : c < k)
    (K : Finset V) (χ : V → Fin c) (hK : K.card = k) :
    C.eval (color χ) < C.eval (clique K) := by
  obtain ⟨_,θ,hθ⟩ := h
  have hc : Simple (color χ) := ⟨by simp [color],fun i j => by simp [color,ne_comm]⟩
  have hk : Simple (clique K) := ⟨by simp [clique],fun i j => by simp [clique,ne_comm,and_comm]⟩
  have hcol : Colorable c (color χ) := ⟨χ,fun _ => id⟩
  have hn : ¬ HasClique k (color χ) := by
    rintro ⟨L,hL,hx⟩
    have := excludes hx hcol
    omega
  exact lt_of_le_of_lt ((hθ _ hc).2 (by split; exact hn; exact hcol))
    ((hθ _ hk).1 ⟨K,hK,fun _ => id⟩)

def achievable (V : Type) [DecidableEq V] (k c : ℕ) (bo ex : Bool) (s : ℕ) :=
  ∃ C : Circuit (V × V) s, SolvesSimple k c bo ex C

/-- Zero by convention outside the achievable range. -/
def simpleMinimum (V : Type) [DecidableEq V] (k c : ℕ) (bo ex : Bool) :=
  if h : ∃ s, achievable V k c bo ex s then Nat.find h else 0

variable [Fintype V]

theorem simple_sandwich (hc : 2 ≤ c) (hck : c < k) (hkn : 2*k ≤ Fintype.card V)
    (bo ex : Bool) (he : ex = true → k = c+1) :
    achievable V k c bo ex (simpleMinimum V k c bo ex) ∧
    (0:ℝ) < simpleMinimum V k c bo ex ∧
    log (simpleMinimum V k c bo ex) ≤ log (minimum V k c bo ex) := by
  obtain ⟨C,hb,θ,hθ⟩ := (minimum_upper V hc hck (by omega) bo ex he).1
  have hall : achievable V k c bo ex (minimum V k c bo ex) := ⟨C,hb,θ,fun x _ => hθ x⟩
  have h : ∃ s, achievable V k c bo ex s := ⟨_,hall⟩
  rw [simpleMinimum,dif_pos h]
  have hw := Nat.find_spec h
  obtain ⟨D,hD⟩ := hw
  have hth := threshold_pos (show 1 < Fintype.card V by omega) (show 0 < c by omega)
  have hw' : 0 < width (Fintype.card V) c := Nat.pow_pos (by omega)
  have hk : 0 < k := by omega
  have hn : 1 < Fintype.card V := by omega
  have hnp : 0 < Fintype.card V := by omega
  have hs : (0:ℝ) < Nat.find h := lt_of_lt_of_le (by positivity)
    (direct_lower_bound D hc hck hkn (hD.tests hck))
  exact ⟨⟨D,hD⟩,hs,log_le_log hs (Nat.cast_le.mpr (Nat.find_min' h hall))⟩
end Comparison.Direct
