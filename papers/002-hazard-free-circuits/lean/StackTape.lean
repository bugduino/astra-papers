import StackProgram

/-! A zero is a leaf. A one combines the last two trees in postorder.
The reader allocates left before right. The writer visits the root
then right then left, pushing each bit at the front of the output. -/
namespace Hazard.Machine.Binary
open Edit Cmd

def bits : Cell → Bits
  | .nil => [false]
  | .pair a b => bits a ++ bits b ++ [true]

theorem bit_length (x : Cell) : (bits x).length = cells x := by
  induction x with
  | nil => rfl
  | pair a b ha hb => simp [bits,cells,ha,hb,add_assoc]

theorem parse (x y : Cell) (v w : Bits) (h : v ++ bits x = w ++ bits y) :
    x = y ∧ v = w := by
  induction x generalizing y v w with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,List.append_cancel_right h⟩
    | pair l r =>
      have bad := congrArg List.getLast? h
      simp [bits,← List.append_assoc] at bad
  | pair a b A B =>
    cases y with
    | nil =>
      have bad := congrArg List.getLast? h
      simp [bits,← List.append_assoc] at bad
    | pair l r =>
      simp only [bits,← List.append_assoc] at h
      have right := B r (v ++ bits a) (w ++ bits l) (List.append_cancel_right h)
      have left := A l v w right.2
      exact ⟨by rw [left.1,right.1],left.2⟩

theorem bits_injective : Function.Injective bits :=
  fun x y h => (parse x y [] [] h).1

def readTag := loop (fun t => t.i.isSome)
  (Cmd.cond (fun t => high t.i)
    (act (fun _ => ⟨stay,stay,stay,stay,stay,stay,pop,stay⟩) ;;ₛ makePair)
    (act fun _ => ⟨push false,stay,stay,stay,stay,stay,pop,stay⟩))

def writeTag := loop (fun t => t.d.isSome)
  (Cmd.cond hasD
    (act (fun _ => ⟨stay,stay,stay,stay,stay,stay,stay,push true⟩) ;;ₛ openPair)
    (act fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,push false⟩))

/-- Execute part of a loop, leaving the rest of the input or
pending traversal intact. -/
def Part (p : Cmd) (x y : Mem) (t : ℕ) :=
  ∀ z n, Can p y z n → Can p x z (t+n)

namespace Part
variable {p : Cmd} {x y z : Mem} {t u : ℕ}
theorem mono (h : Part p x y t) (l : t ≤ u) : Part p x y u :=
  fun a n r => (h a n r).mono (by omega)

theorem trans (h : Part p x y t) (r : Part p y z u) : Part p x z (t+u) :=
  fun a n k => (h a _ (r a n k)).mono (by omega)

theorem step {b : Tops → Bool} (e : b (heads x) = true) (h : Can p x y t) :
    Part (.loop b p) x y (t+1) :=
  fun _ _ r => (Can.more e h r).mono (by omega)
end Part

variable {M l r j : ℕ} {g : Heap} (d s f i o : Bits)

theorem read_leaf (g : Heap) : Part readTag (mem g d s f (false::i) o)
    (mem g (word 0 d) s f i o) 3 := by
  exact Part.step rfl (Can.no rfl (Can.act _ _))

theorem read_pair (L : Legal M g) (G : g.length ≤ M) (X : l ≤ M) (Y : r ≤ M) :
    Part readTag (mem g (word r (word l d)) s f (true::i) o)
      (mem (g ++ [(l,r)]) (word (g.length+1) d) s f i o) (10*chunk M+4) := by
  exact (Part.step (b:=fun t => t.i.isSome) rfl
    (Can.yes (b:=fun t => high t.i) rfl
      (Can.seq (Can.act _ _) (make_ok d s f i o L G X Y)))).mono (by omega)

theorem write_leaf (g : Heap) : Part writeTag (mem g (word 0 d) s f i o)
    (mem g d s f i (false::o)) 3 := by
  exact Part.step rfl (Can.no rfl (Can.act _ _))

theorem write_pair (L : Legal M g) (G : g.length ≤ M) (H : g[j]? = some (l,r)) :
    Part writeTag (mem g (word (j+1) d) s f i o)
      (mem g (word r (word l d)) s f i (true::o)) (10*chunk M+4) := by
  exact (Part.step (b:=fun t => t.d.isSome) rfl
    (Can.yes (b:=hasD) rfl (Can.seq (Can.act _ _) (open_ok d s f i (true::o) L G H)))).mono
      (by omega)

theorem load (x : Cell) (L : Legal M g) (G : (loadHeap g x).heap.length ≤ M) :
    let v := loadHeap g x
    Legal M v.heap ∧ Part readTag (mem g d s f (bits x ++ i) o)
      (mem v.heap (word v.ptr d) s f i o) (rate M * cells x) := by
  have K := cheap M
  induction x generalizing g d i with
  | nil => exact ⟨L,(read_leaf d s f i o g).mono (by simp only [cells,mul_one];omega)⟩
  | pair x y A B =>
    have U := load_ok g x
    have V := load_ok (loadHeap g x).heap y
    have T := allocate (U.result.later V.grows) V.result
    have g₂ := T.grows.length_le.trans G
    have g₁ := V.grows.length_le.trans g₂
    have X := U.result.bound.trans g₁
    have Y := V.result.bound.trans g₂
    obtain ⟨L₁,h⟩ := A d (bits y ++ true::i) L g₁
    obtain ⟨L₂,k⟩ := B (word (loadHeap g x).ptr d) (true::i) L₁ g₂
    simp only [bits,List.append_assoc,List.singleton_append]
    exact ⟨L₂.add X Y,((h.trans k).trans (read_pair d s f i o L₂ g₂ X Y)).mono
      (by simp only [cells,Nat.mul_add,Nat.mul_one];omega)⟩

theorem dump {p : ℕ} {x : Cell} (R : Reads g p x) (L : Legal M g) (G : g.length ≤ M) :
    Part writeTag (mem g (word p d) s f i o)
      (mem g d s f i (bits x ++ o)) (rate M * cells x) := by
  have K := cheap M
  induction R generalizing d o with
  | nil => exact (write_leaf d s f i o g).mono (by simp only [cells,mul_one];omega)
  | @pair j l r x y H lo hi X Y A B =>
    simp only [bits,List.append_assoc,List.singleton_append]
    exact (((write_pair d s f i o L G H).trans (B (word l d) (true::o))).trans
      (A d (bits y ++ true::o))).mono (by simp only [cells,Nat.mul_add,Nat.mul_one];omega)

end Hazard.Machine.Binary
