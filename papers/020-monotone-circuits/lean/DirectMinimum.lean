import DirectUpper
import DirectLoss

/-! Minimum operation count and threshold semantics for the promise
and exact tasks. The Boolean specialization requires only 0/1 sources
and min/max gates. Every statement about a minimum uses an explicit
proof of attainability in the indicated parameter range. -/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] {k c s : ℕ} {bo ex : Bool}

/-- All wires of a Boolean circuit compute bits. -/
theorem Boolean.val_bit {C : Circuit E s} (h : Boolean C)
    (x : E → Bool) (w : Wire E s) (hw : BitWire w) :
    C.val x w = 0 ∨ C.val x w = 1 := by
  cases w with
  | input e => rw [Circuit.val_input]; split <;> simp
  | const r => rw [Circuit.val_const]; exact hw
  | gate i =>
    obtain ⟨hl,hr,ho⟩ := h.2 i
    rw [Circuit.val_gate]
    have hx := Boolean.val_bit h x (C.left i) hl
    have hy := Boolean.val_bit h x (C.right i) hr
    rcases ho with ho | ho <;> rcases hx with hx | hx <;>
      rcases hy with hy | hy <;> rw [ho,hx,hy] <;> norm_num
termination_by w.depthIndex
decreasing_by
  all_goals subst_vars
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

/-- bo selects Boolean gates. ex requires a decision on every input.
In the promise case no answer is imposed outside the promise. -/
def Meets (k c : ℕ) (bo ex : Bool) (C : Circuit (V × V) s) :=
  (bo = true → Boolean C) ∧ ∃ θ : ℝ, ∀ x,
    (HasClique k x → θ < C.eval x) ∧
    ((if ex then ¬HasClique k x else Colorable c x) → C.eval x ≤ θ)

theorem Meets.separates {C : Circuit (V × V) s} (h : Meets k c bo ex C) (hck : c < k)
    (K : Finset V) (χ : V → Fin c) (hK : K.card = k) :
    C.eval (color χ) < C.eval (clique K) := by
  obtain ⟨_,θ,hθ⟩ := h
  have hcol : Colorable c (color χ) := ⟨χ,fun _ => id⟩
  have hn : ¬ HasClique k (color χ) := by
    rintro ⟨L,hL,hx⟩
    have := excludes hx hcol
    omega
  exact lt_of_le_of_lt ((hθ _).2 (by split; exact hn; exact hcol))
    ((hθ _).1 ⟨K,hK,fun _ => id⟩)

/-- The circuit constructed by the partition test uses only Boolean
operations and outputs the prescribed bit. -/
theorem meets_of_solves {C : Circuit (V × V) s} (hb : Boolean C) (h : Solves k c C)
    (hx : k = c+1 → Exact k C) (he : ex = true → k = c+1) :
    Meets k c bo ex C := by
  refine ⟨fun _ => hb,0,fun x => ⟨?_,?_⟩⟩
  · intro hp
    rw [(h x).1 hp]
    exact zero_lt_one
  · split
    · next ht =>
      intro hn
      rw [hx (he ht) x, if_neg hn]
    · intro hn
      rw [(h x).2 hn]

def attainable (V : Type) [DecidableEq V] (k c : ℕ) (bo ex : Bool) (s : ℕ) :=
  ∃ C : Circuit (V × V) s, Meets k c bo ex C

/-- Zero by convention outside the attainable range. -/
def minimum (V : Type) [DecidableEq V] (k c : ℕ) (bo ex : Bool) :=
  if h : ∃ s, attainable V k c bo ex s then Nat.find h else 0

theorem minimum_le (h : attainable V k c bo ex s) :
    minimum V k c bo ex ≤ s := by
  have hex : ∃ s, attainable V k c bo ex s := ⟨_,h⟩
  rw [minimum,dif_pos hex]
  exact Nat.find_min' hex h

variable (V : Type) [Fintype V] [DecidableEq V]

theorem minimum_upper (hc : 2 ≤ c) (hck : c < k) (hkn : k ≤ Fintype.card V)
    (bo ex : Bool) (he : ex = true → k = c+1) :
    attainable V k c bo ex (minimum V k c bo ex) ∧
    (minimum V k c bo ex : ℝ) ≤
      (k : ℝ) * (upperConstant * Fintype.card V / k) ^ (c+1) := by
  obtain ⟨s,C,hb,hsol,hx,hs⟩ := partition_upper V hc hck hkn
  have ha : attainable V k c bo ex s := ⟨C, meets_of_solves hb hsol hx he⟩
  refine ⟨?_,le_trans (Nat.cast_le.mpr (minimum_le ha)) hs⟩
  have hex : ∃ s, attainable V k c bo ex s := ⟨_,ha⟩
  rw [minimum,dif_pos hex]
  exact Nat.find_spec hex

theorem minimum_exact_upper (hk : 0 < k) (bo ex : Bool) :
    minimum V k (k-1) bo ex ≤ (Fintype.card V).choose k * (k^2 + 1) := by
  obtain ⟨s,C,hb,hsol,hx,hs⟩ := enumerate_cliques (V := V) k hk
  exact le_trans (minimum_le (show attainable V k (k-1) bo ex s from
    ⟨C,meets_of_solves hb hsol (fun _ => hx) (by intro; omega)⟩)) hs

theorem minimum_lower (hc : 2 ≤ c) (hck : c < k) (hkn : 2*k ≤ Fintype.card V)
    (bo ex : Bool) (he : ex = true → k = c+1) :
    (k : ℝ) / (width (Fintype.card V) c : ℝ)^2 *
      ((Fintype.card V : ℝ) / (2 * k)) ^ (c+1) ≤ minimum V k c bo ex := by
  obtain ⟨C,hC⟩ := (minimum_upper V hc hck (by omega) bo ex he).1
  exact direct_lower_bound C hc hck hkn (hC.separates hck)

end
end Comparison.Direct
