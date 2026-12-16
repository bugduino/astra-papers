import PairProduct
import KeyProgram

/-! Generating the actual report list and all the encoded state keys.
A palette can contain repeated colors. Its entries are represented
here by the position of their first occurrence. -/
namespace Hazard.Machine
open Cell Build
variable {I : Type} {t : Task I} {k m : I → ℕ}

def coordinates (k : ℕ) := [false,true] ×ˢ List.finRange k
def record {k : ℕ} (r : Build.Report k) := series (fun j => Cell.flag (r j)) (coordinates k)

theorem bools : Runs t (fun _ => series Cell.flag [false,true]) := Runs.literal _

theorem Runs.reports (h : Count t k) (v : Fits t (fun i => 2^(2*k i))) :
    Runs t (fun i => series record (Build.reports (k i))) := by
  let e (i : I) (j : Bool × Fin (k i)) := Cell.pair (Cell.flag j.1) (num j.2.val)
  have r : Runs t (fun i => series (e i) (coordinates (k i))) :=
    Runs.cross (fun _ b j => Cell.pair (Cell.flag b) (num j.val))
      bools (Fits.const 2) (.range h) (by simpa using h.bound)
      (fun _ _ _ _ _ x y => x.both y)
  have u : Fits t (fun i => (coordinates (k i)).length) :=
    ((Fits.const 2).times h.bound).mono (by simp [coordinates,two_mul])
  have nd (i : I) : (coordinates (k i)).Nodup :=
    List.Nodup.product (by decide : [false,true].Nodup) (List.nodup_finRange _)
  have e' : Fits t (fun i => [false,true].length ^ (coordinates (k i)).length) :=
    v.mono (by simp [coordinates,two_mul])
  exact Runs.vectors (fun _ => false) r u bools (Fits.const 2) (by simp) nd e'

def digits (xs : List ℕ) := series num xs

variable {C : I → Type} [∀ i, DecidableEq (C i)] {cs : ∀ i, List (C i)}

def palette {A : Type} [DecidableEq A] (cs : List A) :=
  series (fun c => num (cs.idxOf c)) cs

theorem Runs.keys (z : ∀ i, C i) (h : Count t k) (u : Count t m)
    (colors : Runs t (fun i => palette (cs i))) (len : Fits t (fun i => (cs i).length))
    (pos : ∀ i, 0 < (cs i).length) (size : Fits t (fun i => (cs i).length^(m i))) :
    Runs t (fun i => series digits (Direct.Flat.codes (cs i) (z i) (m i) (k i))) := by
  have P := Runs.vectors (ys:=cs) (d:=fun i c => num ((cs i).idxOf c)) z
    (.range u) (by simpa using u.bound) colors len pos (fun _ => List.nodup_finRange _)
    (by simpa using size)
  have Q := Runs.vectors (xs:=fun _ => [false,true]) (ys:=fun i => List.finRange (k i+1))
    (fun _ => 0) bools (Fits.const 2) (.range h.succ) (by simpa using h.succ.bound)
    (by simp) (fun _ => (by decide : [false,true].Nodup))
    (by simpa [sq] using h.succ.bound.times h.succ.bound)
  let a (i : I) (p : Fin (m i) → C i) :=
    series (fun j => num ((cs i).idxOf (p j))) (List.finRange (m i))
  let b (i : I) (p : Bool → Fin (k i+1)) :=
    series (fun j => num (p j).val) [false,true]
  have H := Runs.cross (e:=a) (d:=b)
    (xs:=fun i => functions (cs i) (z i) (List.finRange (m i)))
    (ys:=fun i => functions (List.finRange (k i+1)) 0 [false,true])
    (fun i p q => Cell.pair (num (q false).val) (Cell.pair (num (q true).val) (a i p)))
    P (by simpa only [functions_length,List.length_finRange] using size)
    Q (by simpa [functions_length,sq] using h.succ.bound.times h.succ.bound)
    (fun _ _ _ _ _ x y => y.fst.both (y.snd.fst.both x))
  apply H.cast
  intro i
  simp only [Direct.Flat.codes,states,series,List.map_map]
  apply congrArg line
  apply List.map_congr_left
  intro p _
  simp only [digits,Direct.Flat.encode,List.ofFn_eq_map,Function.comp_apply,series_cons,
    a,series,List.map_map,List.map_cons]
  rfl

#print axioms Runs.keys
#print axioms Runs.reports

end Hazard.Machine
