import StackWords

/-! Scan records from the oldest end, reversing visited fields onto
the undo stack. Restoring this stack reconstitutes the exact heap. -/
namespace Hazard.Machine.Binary
open Edit Cmd

section
variable (d s f h z a i o : Bits) (n : ℕ)

def advance : Cmd :=
  act (fun _ => ⟨stay,stay,stay,stay,push false,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.h) (act (fun _ => ⟨stay,stay,stay,pop,push true,stay,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,stay,stay,pop,stay,stay,stay,stay⟩)

theorem advance_ok : Can advance ⟨d,s,f,word n h,z,a,i,o⟩ ⟨d,s,f,h,word n z,a,i,o⟩ (2*n+5) := by
  unfold advance
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨d,s,f,word 0 h,word n z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨d,s,f,word l h,word j z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def backUp : Cmd :=
  act (fun _ => ⟨stay,stay,stay,push false,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.z) (act (fun _ => ⟨stay,stay,stay,push true,pop,stay,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,stay,stay,stay,pop,stay,stay,stay⟩)

theorem backUp_ok : Can backUp ⟨d,s,f,h,word n z,a,i,o⟩ ⟨d,s,f,word n h,z,a,i,o⟩ (2*n+5) := by
  unfold backUp
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨d,s,f,word n h,word 0 z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨d,s,f,word j h,word l z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def takeField : Cmd :=
  act (fun _ => ⟨push false,stay,stay,stay,push false,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.h) (act (fun _ => ⟨push true,stay,stay,pop,push true,stay,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,stay,stay,pop,stay,stay,stay,stay⟩)

theorem takeField_ok : Can takeField ⟨d,s,f,word n h,z,a,i,o⟩ ⟨word n d,s,f,h,word n z,a,i,o⟩ (2*n+5) := by
  unfold takeField
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word n d,s,f,word 0 h,word n z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word j d,s,f,word l h,word j z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega


end

def pack : Heap → Bits
  | [] => []
  | (x,y) :: h => word x (word y (pack h))

def back : Heap → Bits → Bits
  | [],z => z
  | (x,y) :: h,z => back h (word y (word x z))

theorem back_append (g h : Heap) (z : Bits) :
    back (g ++ h) z = back h (back g z) := by
  induction g generalizing z with
  | nil => rfl
  | cons p g ih => cases p; simp [back,ih]

theorem present (n : ℕ) (d : Bits) : (word n d).head?.isSome = true := by
  cases n <;> rfl

def Legal (M : ℕ) (g : Heap) : Prop := ∀ p ∈ g, p.1 ≤ M ∧ p.2 ≤ M
def unitCost (M : ℕ) := 4*M+16
def chunk (M : ℕ) := M * unitCost M + unitCost M
def rate (M : ℕ) := 200 * chunk M

variable {M x y : ℕ} {g h : Heap}
theorem small (M : ℕ) : 4*M+16 ≤ chunk M := Nat.le_add_left _ _

theorem Legal.add (L : Legal M g) (a : x ≤ M) (b : y ≤ M) :
    Legal M (g ++ [(x,y)]) := by
  intro p hp
  rcases List.mem_append.mp hp with r | r
  · exact L _ r
  · rw [List.mem_singleton.mp r]; exact ⟨a,b⟩

def nextPair := advance ;;ₛ advance
def scan := loop (fun t => t.h.isSome)
  (nextPair ;;ₛ act fun _ => ⟨stay,stay,stay,stay,stay,push true,stay,stay⟩)
def seek := loop (fun t => high t.d)
  (nextPair ;;ₛ act fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩)
def rewind := loop (fun t => t.z.isSome) (backUp ;;ₛ backUp)

variable (d s f z a i o : Bits)

theorem scan_ok (L : Legal M g) (r : ℕ) :
    Can scan ⟨d,s,f,pack g,z,word r a,i,o⟩
      ⟨d,s,f,[],back g z,word (r+g.length) a,i,o⟩ (g.length * unitCost M+1) := by
  induction g generalizing z r with
  | nil => simp only [List.length_nil,zero_mul,add_zero]; exact .done rfl
  | cons p g ih =>
    obtain ⟨l,u⟩ := p
    have B : l ≤ M ∧ u ≤ M := L (l,u) (by simp)
    have G : Legal M g := fun p hp => L p (by simp [hp])
    rw [List.length_cons,back,pack,show r+(g.length+1) = r+1+g.length by omega,Nat.succ_mul]
    refine (Can.more (present l _) (Can.seq (Can.seq (advance_ok _ _ _ _ _ _ _ _ l)
      (advance_ok _ _ _ _ _ _ _ _ u)) (Can.act _ _)) (ih _ G (r+1))).mono ?_
    unfold unitCost; omega

theorem seek_ok (L : Legal M g) (h : Heap) :
    Can seek ⟨word g.length d,s,f,pack (g++h),z,a,i,o⟩
      ⟨word 0 d,s,f,pack h,back g z,a,i,o⟩ (g.length * unitCost M+1) := by
  induction g generalizing z with
  | nil => simp only [List.length_nil,zero_mul]; exact .done rfl
  | cons p g ih =>
    obtain ⟨l,u⟩ := p
    have B : l ≤ M ∧ u ≤ M := L (l,u) (by simp)
    have G : Legal M g := fun p hp => L p (by simp [hp])
    rw [List.length_cons,back,List.cons_append,pack,Nat.succ_mul]
    refine (Can.more (b:=fun t => high t.d)
      (p:=nextPair ;;ₛ act fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩)
      (x:=⟨word (g.length+1) d,s,f,word l (word u (pack (g++h))),z,a,i,o⟩) rfl
      (Can.seq (Can.seq (advance_ok _ _ _ _ _ _ _ _ l)
      (advance_ok _ _ _ _ _ _ _ _ u)) (Can.act _ _)) (ih _ G)).mono ?_
    unfold unitCost; omega

theorem rewind_ok (L : Legal M g) (h : Heap) :
    Can rewind ⟨d,s,f,pack h,back g [],a,i,o⟩
      ⟨d,s,f,pack (g++h),[],a,i,o⟩ (g.length * unitCost M+1) := by
  induction g using List.reverseRecOn generalizing h with
  | nil => simp only [List.length_nil,zero_mul]; exact .done rfl
  | append_singleton g p ih =>
    obtain ⟨l,u⟩ := p
    have B : l ≤ M ∧ u ≤ M := L (l,u) (by simp)
    have G : Legal M g := fun p hp => L p (by simp [hp])
    rw [back_append,back,back,List.append_assoc,List.singleton_append,List.length_append,
        List.length_singleton,Nat.succ_mul]
    refine (Can.more (present u _) ((backUp_ok _ _ _ _ _ _ _ _ u).seq
      (backUp_ok _ _ _ _ _ _ _ _ l)) (ih G ((l,u)::h))).mono ?_
    unfold unitCost; omega

def makePair : Cmd :=
  act (fun _ => ⟨stay,stay,stay,stay,stay,push false,stay,stay⟩) ;;ₛ
  act (fun _ => ⟨stay,stay,stay,stay,stay,push true,stay,stay⟩) ;;ₛ
  scan ;;ₛ storeH ;;ₛ storeH ;;ₛ scratch ;;ₛ rewind

def popD := act fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩
def openPair := popD ;;ₛ seek ;;ₛ popD ;;ₛ takeField ;;ₛ takeField ;;ₛ rewind

/-- Only notation for the boundary between two routines. Neither
the natural numbers nor the structured heap are machine operands. -/
def mem (g : Heap) (d s f i o : Bits) : Mem := ⟨d,s,f,pack g,[],[],i,o⟩

theorem make_ok (L : Legal M g) (G : g.length ≤ M) (X : x ≤ M) (Y : y ≤ M) :
    Can makePair (mem g (word y (word x d)) s f i o)
      (mem (g ++ [(x,y)]) (word (g.length+1) d) s f i o) (10 * chunk M) := by
  have C := scan_ok (word y (word x d)) s f [] [] i o L 1
  rw [add_comm 1] at C
  have B := rewind_ok (word (g.length+1) d) s f [] i o L [(x,y)]
  refine (Can.seq (Can.act _ _) (Can.seq (Can.act _ _) (C.seq
    ((storeH_ok _ _ _ _ _ _ _ _ y).seq ((storeH_ok _ _ _ _ _ _ _ _ x).seq
      ((scratch_ok _ _ _ _ _ _ _ _ (g.length+1)).seq B)))))).mono ?_
  have := Nat.mul_le_mul_right (unitCost M) G
  unfold chunk unitCost at *
  omega

theorem open_at (L : Legal M (g ++ (x,y) :: h)) (G : (g ++ (x,y) :: h).length ≤ M) :
    Can openPair (mem (g ++ (x,y) :: h) (word (g.length+1) d) s f i o)
      (mem (g ++ (x,y) :: h) (word y (word x d)) s f i o) (10 * chunk M) := by
  have X : x ≤ M ∧ y ≤ M := L (x,y) (by simp)
  have A : Legal M g := fun p hp => L p (by simp [hp])
  have U : Legal M (g ++ [(x,y)]) := A.add X.1 X.2
  have B := rewind_ok (word y (word x d)) s f [] i o U h
  rw [back_append,back,back,List.append_assoc,List.singleton_append] at B
  have C := seek_ok d s f [] [] i o A ((x,y)::h)
  refine (Can.seq (Can.act _ _) (C.seq (Can.seq (Can.act _ _)
    ((takeField_ok _ _ _ _ _ _ _ _ x).seq ((takeField_ok _ _ _ _ _ _ _ _ y).seq B))))).mono ?_
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at G ⊢
  have U1 := Nat.mul_le_mul_right (unitCost M) (show g.length ≤ M by omega)
  have U2 := Nat.mul_le_mul_right (unitCost M) (show g.length+1 ≤ M by omega)
  unfold chunk unitCost at *
  omega

theorem open_ok {r : ℕ} (L : Legal M g) (G : g.length ≤ M) (B : g[r]? = some (x,y)) :
    Can openPair (mem g (word (r+1) d) s f i o)
      (mem g (word y (word x d)) s f i o) (10 * chunk M) := by
  obtain ⟨e,eq⟩ := List.getElem?_eq_some_iff.mp B
  have E : g = g.take r ++ (x,y) :: g.drop (r+1) := by
    rw [← eq,← List.drop_eq_getElem_cons e,List.take_append_drop]
  have V := open_at (g:=g.take r) (h:=g.drop (r+1)) (x:=x) (y:=y) d s f i o
    (by rw [← E];exact L) (by rw [← E];exact G)
  rwa [← E,List.length_take,min_eq_left e.le] at V

end Hazard.Machine.Binary
