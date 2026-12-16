import GateLine

/-! Write a valid sequence of numbered instructions. Read it back using
only the input dimension and the field width. No table of positions or
separately provided instruction count is needed. -/
namespace Hazard.Build.Direct.Flat.Format
open Emit

variable {n : ℕ}

def writeAll (w : ℕ) : Mem (Fin n) → Stream × ℕ
  | [] => ([],1)
  | op :: t =>
    let l := writeAll w t
    let a := writeLine w op l.1
    (a.1,a.2+l.2+1)

def readAll (n w : ℕ) : ℕ → Stream → Option (Mem (Fin n))
  | 0,s => if s.isEmpty then some [] else none
  | t+1,s =>
    if s.isEmpty then some []
    else if s.length < 2*w+3 then none
    else
      let z := readRecord n w s
      match z.1 with
      | none => none
      | some o => (readAll n w t z.2).map (fun os => o::os)

def unpack (n w : ℕ) (s : Stream) := readAll n w s.length s

theorem written (w r : ℕ) (pr : Mem (Fin n)) (v : valid pr) (b : n+pr.length ≤ r) :
    (writeAll w pr).1.length = pr.length*(2*w+3) ∧
    (writeAll w pr).2 ≤ pr.length*(wordCost w r+1)+1 := by
  induction pr with
  | nil => simp [writeAll]
  | cons op t ih =>
    rw [List.length_cons] at b
    obtain ⟨len,le⟩ := ih v.2 (by omega)
    obtain ⟨lh,fee⟩ := duration w op (writeAll w t).1 t.length r v.1 (by omega)
    simp only [writeAll,List.length_cons,Nat.succ_mul t.length]
    constructor <;> omega

theorem exact_read (w : ℕ) (pr : Mem (Fin n)) (v : valid pr) (room : n+pr.length < 2^w)
    (fuel : ℕ) (hf : pr.length ≤ fuel) :
    readAll n w fuel (writeAll w pr).1 = some pr := by
  induction pr generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons op t ih =>
    rw [List.length_cons] at hf room
    cases fuel with
    | zero => omega
    | succ fuel =>
      let s := (writeAll w t).1
      have lh := (duration w op s t.length _ v.1 le_rfl).1
      have ne : (writeLine w op s).1.isEmpty = false := rfl
      have ok : ¬ (writeLine w op s).1.length < 2*w+3 := by omega
      change readAll n w (fuel+1) (writeLine w op s).1 = _
      rw [readAll,if_neg (by simp [ne]),if_neg ok,read_after _ _ _ _ v.1 (by omega)]
      have H : readAll n w fuel s = some t := ih v.2 (by omega) _ (by omega)
      simp [H]

theorem round_trip (w : ℕ) (pr : Mem (Fin n)) (v : valid pr) (room : n+pr.length < 2^w) :
    unpack n w (writeAll w pr).1 = some pr := by
  apply exact_read _ _ v room
  rw [(written _ _ _ v le_rfl).1]
  exact Nat.le_mul_of_pos_right _ (by omega)

def demo : Mem (Fin 2) := [.gate false 0 1,.neg 1,.con true,.inp 1]

#guard (writeAll 3 demo).1.length == 36
#guard (unpack 2 3 (writeAll 3 demo).1).isSome
#guard (unpack 2 3 ((writeAll 3 demo).1.drop 1)).isNone

#print axioms round_trip

end Hazard.Build.Direct.Flat.Format
