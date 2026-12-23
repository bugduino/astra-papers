import StackHeap

/-! Compilation of the pointer instruction set. The data stack carries
one result per call. Saved environments have a separate stack. A zero
frame bit stops a fold, even inside another fold. -/
namespace Hazard.Machine.Binary
open Edit Cmd

def hasD (t : Tops) := high t.d
def hasF (t : Tops) := high t.f
def idle := act fun _ => ⟨stay,stay,stay,stay,stay,stay,stay,stay⟩
def nilD := act fun _ => ⟨push false,stay,stay,stay,stay,stay,stay,stay⟩
def pushF (b : Bool) := act fun _ => ⟨stay,stay,push b,stay,stay,stay,stay,stay⟩
def popF := act fun _ => ⟨stay,stay,pop,stay,stay,stay,stay,stay⟩

def projectL := Cmd.cond hasD (openPair ;;ₛ discard) idle
def projectR := Cmd.cond hasD (openPair ;;ₛ save ;;ₛ discard ;;ₛ restore) idle

def downStep := openPair ;;ₛ swapD ;;ₛ toFold ;;ₛ pushF true
def down := loop hasD downStep
def feed := swapD ;;ₛ makePair
def upStep (p : Cmd) := popF ;;ₛ fromFold ;;ₛ feed ;;ₛ copyS ;;ₛ feed ;;ₛ p
def up (p : Cmd) := loop hasF (upStep p)
def foldCode (a b c : Cmd) :=
  copyD ;;ₛ a ;;ₛ copyS ;;ₛ b ;;ₛ save ;;ₛ pushF false ;;ₛ down ;;ₛ popD ;;ₛ
  restore ;;ₛ up c ;;ₛ popF ;;ₛ restore ;;ₛ discard

def emit : Code → Cmd
  | .val => idle
  | .empty => discard ;;ₛ nilD
  | .fst p => emit p ;;ₛ projectL
  | .snd p => emit p ;;ₛ projectR
  | .cons p q => copyD ;;ₛ emit p ;;ₛ restore ;;ₛ emit q ;;ₛ makePair
  | .seq p q => emit p ;;ₛ emit q
  | .test d p q => copyD ;;ₛ emit d ;;ₛ
      Cmd.cond hasD (discard ;;ₛ restore ;;ₛ emit p) (discard ;;ₛ restore ;;ₛ emit q)
  | .fold a b c => foldCode (emit a) (emit b) (emit c)

def Implements (p : Cmd) (proc : Proc) :=
  ∀ {g : Heap} {e M : ℕ} {u : Cell}, Reads g e u → Legal M g →
    (proc g e).heap.length ≤ M →
    Legal M (proc g e).heap ∧
    ∀ d s f i o, Can p (mem g (word e d) s f i o)
      (mem (proc g e).heap (word (proc g e).ptr d) s f i o) (rate M * (proc g e).time)

variable {M e j l r : ℕ} {g : Heap} {u : Cell}

theorem cheap (M : ℕ) : 4*M+16 ≤ chunk M ∧ rate M = 200*chunk M :=
  ⟨small M,rfl⟩

theorem leave (d s f i o : Bits) : Can idle (mem g d s f i o) (mem g d s f i o) 1 :=
  Can.act _ _

theorem rmD (d s f i o : Bits) :
    Can popD (mem g (false::d) s f i o) (mem g d s f i o) 1 := Can.act _ _

theorem putF (b : Bool) (d s f i o : Bits) :
    Can (pushF b) (mem g d s f i o) (mem g d s (b::f) i o) 1 := Can.act _ _

theorem rmF (b : Bool) (d s f i o : Bits) :
    Can popF (mem g d s (b::f) i o) (mem g d s f i o) 1 := Can.act _ _

theorem nullD (d s f i o : Bits) :
    Can nilD (mem g d s f i o) (mem g (word 0 d) s f i o) 1 := Can.act _ _

theorem project_ok (R : Reads g e u) (L : Legal M g) (G : g.length ≤ M) (d s f i o : Bits) :
    Can projectL (mem g (word e d) s f i o)
      (mem g (word (view g e).1 d) s f i o) (100*chunk M) ∧
    Can projectR (mem g (word e d) s f i o)
      (mem g (word (view g e).2 d) s f i o) (100*chunk M) := by
  have K := small M
  cases R with
  | nil =>
    constructor <;> exact (Can.no (b:=hasD) rfl (leave _ _ _ _ _)).mono (by omega)
  | @pair j l r x y H lo hi X Y =>
    have := X.bound
    have := Y.bound
    simp only [view,H,Option.getD_some]
    have A := open_ok d s f i o L G H
    constructor
    · exact (Can.yes (b:=hasD) rfl (A.seq
        (discard_ok _ _ _ _ _ _ _ _ r))).mono (by omega)
    · exact (Can.yes (b:=hasD) rfl (A.seq ((save_ok _ _ _ _ _ _ _ _ r).seq
        ((discard_ok _ _ _ _ _ _ _ _ l).seq (restore_ok _ _ _ _ _ _ _ _ r))))).mono (by omega)

theorem down_ok (H : g[j]? = some (l,r)) (L : Legal M g) (G : g.length ≤ M)
    (d s f i o : Bits) :
    Can downStep (mem g (word (j+1) d) s f i o)
      (mem g (word r d) s (true :: word l f) i o) (30*chunk M) := by
  have B : l ≤ M ∧ r ≤ M := L (l,r) (List.mem_of_getElem? H)
  have := small M
  exact ((open_ok _ _ _ _ _ L G H).seq ((swapD_ok _ _ _ _ _ _ _ _ _ _).seq
    ((toFold_ok _ _ _ _ _ _ _ _ _).seq (putF _ _ _ _ _ _)))).mono (by omega)

theorem feed_ok (L : Legal M g) (G : g.length ≤ M) (X : l ≤ M) (Y : r ≤ M)
    (d s f i o : Bits) :
    Can feed (mem g (word l (word r d)) s f i o)
      (mem (g ++ [(l,r)]) (word (g.length+1) d) s f i o) (20*chunk M) := by
  have := small M
  exact ((swapD_ok _ _ _ _ _ _ _ _ l r).seq (make_ok _ _ _ _ _ L G X Y)).mono (by omega)

end Hazard.Machine.Binary
