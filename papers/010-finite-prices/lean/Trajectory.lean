import WalkLists
import QuickWalk
namespace Astra.Moment
noncomputable section
open Classical Finset Module Submodule Finite Walk
variable {l d R m t h q u e z p r j : ℕ}

abbrev Prefix (m d l : ℕ) := Walk.Path (Cube (bits (lev (d*l)))) Move m
def startBits (m d l : ℕ) := bits (lev (d*l))+1840*m
def marks (x : Prefix m d l) := tuples (run (d*l)) (Walk.read d l) x
lemma prefix_count (m d l : ℕ) :
    Fintype.card (Prefix m d l) = 2^startBits m d l := by
  rw [Fintype.card_prod,cube_card,Fintype.card_fun,move_card,Fintype.card_fin,
    ← pow_mul,← pow_add]; rfl
lemma prefix_width (m d l : ℕ) : startBits m d l ≤ 368*(d*l+1)+1840*m :=
  Nat.add_le_add_right (Walk.width _).2.1 _
lemma public_bank (hu : 0 < u) (room : 2^l + m*d/u ≤ q) (pad : q*u ≤ e*m) :
    ∃ bank : Prefix m d l → Fin q → Fin u → Fin m,
      ∀ x, Fits (e:=e) (marks x) (bank x) := by
  choose f hf using fun x : Prefix m d l => fits (marks x) hu
    (by rw [cube_card]; exact room : Fintype.card (Cube l) + m*d/u ≤ q) pad
  exact ⟨f,hf⟩
theorem explicit_lists
    (hr : 0 < R) (large : 1024*p ≤ d) (hj : p = 2^j) (rare : 2^160*R ≤ 16^p)
    (len : m ≤ 2^140*z) (test : 4*z ≤ t*R)
    (entropy : 7*(2^l*(R*R)) + r ≤ z)
    (le : q ≤ 2*2^l) (ht : 0 < t) (fit : t*R < h)
    (bank : Prefix m d l → Fin q → Fin u → Fin m)
    (valid : ∀ x, Fits (e:=e) (marks x) (bank x)) :
    2^r * (univ.filter fun x => ¬(Dense (bank x) (e+d) ∧ Wide (bank x) R h)).card ≤
      2^startBits m d l := by
  rw [← prefix_count]
  exact compressed (run (d*l)) (run_gap _) (Walk.read d l)
    hr large hj rare len test (by rw [cube_card]; exact entropy)
    (by rw [cube_card]; exact le) ht fit bank valid

#print axioms explicit_lists
end
end Astra.Moment
