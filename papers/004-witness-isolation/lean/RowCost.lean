import Resolve
namespace Iso.Ret
noncomputable section
open Finset
variable {I X : Type} [DecidableEq I] [Fintype I]
variable {A : Bank X} (M : X → Ret I) (r : X → Row I)

def bank (M : X → Ret I) : Bank X :=
  both (single fun x => (M x).ok)
    (ports (fun x (p : I × Option I) => coeff ((M x).col p.1) p.2))

def avail (A : Bank X) (M : X → Ret I) := feeds A (bank M)
def visible (A : Bank X) (r : X → Row I) := ∀ j, Sig A 0 (fun x => coeff (r x) j)

omit [Fintype I] in
theorem ok_sig (h : avail A M) : Sig A 0 (fun x => (M x).ok) :=
  (Net.route h).useWire (.inl rfl)

omit [Fintype I] in
theorem col_sig (h : avail A M) (i : I) (j : Option I) :
    Sig A 0 (fun x => coeff ((M x).col i) j) :=
  (Net.route h).useWire (.inr ⟨(i,j),rfl⟩)

def evalCost (d : ℕ) := d*2
def testCost (d : ℕ) := d*(evalCost d+2)
def scanCost (d : ℕ) := d*((testCost d+testCost d+1)+(testCost d+testCost d+1)+4)
def moveCost (d : ℕ) := d*(scanCost d+2)
def checkCost (d : ℕ) := d*(moveCost d+2)
def statusCost (d : ℕ) := (testCost d+1+(checkCost d+1)+1)+1
def fixCost (d : ℕ) :=
  testCost d+testCost d+(evalCost d+evalCost d+1+moveCost d+1)+evalCost d+4
def stepCost (d : ℕ) := statusCost d+d*(d+1)*(fixCost d+fixCost d+1)

local notation "d" => Fintype.card I

theorem act_const (h : avail A M) (v : V I) (i : I) :
    Sig A (evalCost d) (fun x => (M x).act v i) := by
  simpa only [zero_add,evalCost] using dot (fun x => (M x).col i)
    (fun _ => v) (col_sig M h i) (fun j => fixed A (v j))

theorem test_const (h : avail A M) (hr : visible A r) (v : V I) :
    Sig A (testCost d) (fun x => ((M x).test (r x)).val v) := by
  simpa only [zero_add,add_zero,testCost] using dot r
    (fun x => (M x).act v) hr (act_const M h v)

theorem scan_sig (h : avail A M) (hr : visible A r) (i : I) :
    Sig A (scanCost d) (fun x => pivot ((M x).test (r x)) i) := by
  let c := testCost d + testCost d + 1
  have hh (l : List I) : Sig A (l.length*(c+c+4))
      (fun x => scan ((M x).test (r x)) l i) := by
    induction l with
    | nil => simpa [scan] using fixed A (origin I i)
    | cons j l ih =>
      have u := (test_const M r h hr (basis j)).two (test_const M r h hr (origin I)) xor
      have k := u.mux (fixed A (basis j i)) ih
      rw [List.length_cons,add_mul,one_mul]
      simp only [scan,ite_apply]
      exact k.allow (by unfold c; omega)
  simpa only [length_toList,card_univ] using hh univ.toList

theorem move_sig (h : avail A M) (hr : visible A r) (i : I) :
    Sig A (moveCost d) (fun x => (M x).act (pivot ((M x).test (r x))) i) := by
  simpa only [zero_add,add_zero,moveCost] using dot (fun x => (M x).col i)
    (fun x => pivot ((M x).test (r x))) (col_sig M h i) (scan_sig M r h hr)

theorem check_sig (h : avail A M) (hr : visible A r) :
    Sig A (checkCost d)
      (fun x => ((M x).test (r x)).val (pivot ((M x).test (r x)))) := by
  simpa only [zero_add,add_zero,checkCost] using dot r
    (fun x => (M x).act (pivot ((M x).test (r x)))) hr (move_sig M r h hr)

theorem status_sig (h : avail A M) (hr : visible A r) :
    Sig A (statusCost d) (fun x => ((M x).step (r x)).ok) := by
  have k := (test_const M r h hr (origin I)).neg.two (check_sig M r h hr).neg or
  simpa only [zero_add,statusCost] using (ok_sig M h).two k and

theorem fix_sig (h : avail A M) (hr : visible A r) (v : V I) (i : I) :
    Sig A (fixCost d) (fun x => (M x).fixPoint (r x) v i) := by
  have tx := act_const M h v i
  have k := (tx.two (act_const M h (origin I) i) xor).two (move_sig M r h hr i) xor
  simp only [fixPoint,ite_apply,tri]
  exact (test_const M r h hr v).mux k tx

theorem step_net (h : avail A M) (hr : visible A r) :
    Net A (stepCost d) (bank fun x => (M x).step (r x)) := by
  have hh (p : I × Option I) :
      Sig A (fixCost d+fixCost d+1) (fun x => coeff (((M x).step (r x)).col p.1) p.2) := by
    rcases p with ⟨i,_|j⟩
    · exact (fix_sig M r h hr (origin I) i).allow (by omega)
    · exact (fix_sig M r h hr (basis j) i).two (fix_sig M r h hr (origin I) i) xor
  unfold stepCost bank
  rw [← Fintype.card_option,← Fintype.card_prod]
  exact (status_sig M r h hr).join (parallel hh)

end
end Iso.Ret
