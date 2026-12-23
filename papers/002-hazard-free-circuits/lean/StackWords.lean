import StackControl

/-! Address words are unary strings 1^n 0. No word is copied as a
unit. The loop invariant below covers every single-bit shuttle. -/
namespace Hazard.Machine.Binary
open Edit Cmd

def word : ℕ → Bits → Bits
  | 0,t => false :: t
  | n+1,t => true :: word n t

def high (b : Option Bool) : Bool := b.getD false

theorem shuttle {b : Tops → Bool} {p : Cmd} (v : ℕ → ℕ → Mem)
    (stop : ∀ j, b (heads (v 0 j)) = false)
    (go : ∀ l j, b (heads (v (l+1) j)) = true)
    (step : ∀ l j, Can p (v (l+1) j) (v l (j+1)) 1) (n j : ℕ) :
    Can (.loop b p) (v n j) (v 0 (n+j)) (2*n+1) := by
  induction n generalizing j with
  | zero => rw [zero_add, mul_zero]; exact .done (stop _)
  | succ n ih =>
    rw [show n+1+j = n+(j+1) by omega]
    exact (Can.more (go _ _) (step _ _) (ih _)).mono (by omega)

variable (d s f h z a i o : Bits) (n : ℕ)

def save : Cmd :=
  act (fun _ => ⟨stay,push false,stay,stay,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.d) (act fun _ => ⟨pop,push true,stay,stay,stay,stay,stay,stay⟩) ;;ₛ
  act (fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩)

theorem save_ok : Can save ⟨word n d,s,f,h,z,a,i,o⟩ ⟨d,word n s,f,h,z,a,i,o⟩ (2*n+5) := by
  unfold save
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word 0 d,word n s,f,h,z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word l d,word j s,f,h,z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def restore : Cmd :=
  act (fun _ => ⟨push false,stay,stay,stay,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.s) (act (fun _ => ⟨push true,pop,stay,stay,stay,stay,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,pop,stay,stay,stay,stay,stay,stay⟩)

theorem restore_ok : Can restore ⟨d,word n s,f,h,z,a,i,o⟩ ⟨word n d,s,f,h,z,a,i,o⟩ (2*n+5) := by
  unfold restore
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word n d,word 0 s,f,h,z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word j d,word l s,f,h,z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def toFold : Cmd :=
  act (fun _ => ⟨stay,stay,push false,stay,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.d) (act (fun _ => ⟨pop,stay,push true,stay,stay,stay,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩)

theorem toFold_ok : Can toFold ⟨word n d,s,f,h,z,a,i,o⟩ ⟨d,s,word n f,h,z,a,i,o⟩ (2*n+5) := by
  unfold toFold
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word 0 d,s,word n f,h,z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word l d,s,word j f,h,z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def fromFold : Cmd :=
  act (fun _ => ⟨push false,stay,stay,stay,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.f) (act (fun _ => ⟨push true,stay,pop,stay,stay,stay,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,stay,pop,stay,stay,stay,stay,stay⟩)

theorem fromFold_ok : Can fromFold ⟨d,s,word n f,h,z,a,i,o⟩ ⟨word n d,s,f,h,z,a,i,o⟩ (2*n+5) := by
  unfold fromFold
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word n d,s,word 0 f,h,z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word j d,s,word l f,h,z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def storeH : Cmd :=
  act (fun _ => ⟨stay,stay,stay,push false,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.d) (act (fun _ => ⟨pop,stay,stay,push true,stay,stay,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩)

theorem storeH_ok : Can storeH ⟨word n d,s,f,h,z,a,i,o⟩ ⟨d,s,f,word n h,z,a,i,o⟩ (2*n+5) := by
  unfold storeH
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word 0 d,s,f,word n h,z,a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word l d,s,f,word j h,z,a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def scratch : Cmd :=
  act (fun _ => ⟨push false,stay,stay,stay,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.a) (act (fun _ => ⟨push true,stay,stay,stay,stay,pop,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,stay,stay,stay,stay,pop,stay,stay⟩)

theorem scratch_ok : Can scratch ⟨d,s,f,h,z,word n a,i,o⟩ ⟨word n d,s,f,h,z,a,i,o⟩ (2*n+5) := by
  unfold scratch
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word n d,s,f,h,z,word 0 a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word j d,s,f,h,z,word l a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def resave : Cmd :=
  act (fun _ => ⟨stay,push false,stay,stay,stay,stay,stay,stay⟩) ;;ₛ
  loop (fun t => high t.a) (act (fun _ => ⟨stay,push true,stay,stay,stay,pop,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,stay,stay,stay,stay,pop,stay,stay⟩)

theorem resave_ok : Can resave ⟨d,s,f,h,z,word n a,i,o⟩ ⟨d,word n s,f,h,z,a,i,o⟩ (2*n+5) := by
  unfold resave
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨d,word n s,f,h,z,word 0 a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨d,word j s,f,h,z,word l a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def forkD : Cmd :=
  act (fun _ => ⟨stay,push false,stay,stay,stay,push false,stay,stay⟩) ;;ₛ
  loop (fun t => high t.d) (act (fun _ => ⟨pop,push true,stay,stay,stay,push true,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩)

theorem forkD_ok : Can forkD ⟨word n d,s,f,h,z,a,i,o⟩ ⟨d,word n s,f,h,z,word n a,i,o⟩ (2*n+5) := by
  unfold forkD
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word 0 d,word n s,f,h,z,word n a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word l d,word j s,f,h,z,word j a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega

def forkS : Cmd :=
  act (fun _ => ⟨push false,stay,stay,stay,stay,push false,stay,stay⟩) ;;ₛ
  loop (fun t => high t.s) (act (fun _ => ⟨push true,pop,stay,stay,stay,push true,stay,stay⟩)) ;;ₛ
  act (fun _ => ⟨stay,pop,stay,stay,stay,stay,stay,stay⟩)

theorem forkS_ok : Can forkS ⟨d,word n s,f,h,z,a,i,o⟩ ⟨word n d,s,f,h,z,word n a,i,o⟩ (2*n+5) := by
  unfold forkS
  refine (Can.seq (Can.act _ _) (Can.seq (t:=2*n+1)
    (y:=⟨word n d,word 0 s,f,h,z,word n a,i,o⟩) ?_ (Can.act _ _))).mono ?_
  · exact shuttle (fun l j => ⟨word j d,word l s,f,h,z,word j a,i,o⟩)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0
  · omega


def discard : Cmd :=
  loop (fun t => high t.d) (act fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩) ;;ₛ
  act (fun _ => ⟨pop,stay,stay,stay,stay,stay,stay,stay⟩)

theorem discard_ok : Can discard ⟨word n d,s,f,h,z,a,i,o⟩ ⟨d,s,f,h,z,a,i,o⟩ (2*n+3) := by
  refine Can.seq (t:=2*n+1) (y:=⟨word 0 d,s,f,h,z,a,i,o⟩) ?_ (Can.act _ _)
  exact shuttle (fun l _ => ⟨word l d,s,f,h,z,a,i,o⟩)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Can.act _ _) n 0

def copyD := forkD ;;ₛ scratch
def copyS := forkS ;;ₛ resave
def swapD := save ;;ₛ toFold ;;ₛ restore ;;ₛ fromFold

theorem copyD_ok : Can copyD ⟨word n d,s,f,h,z,a,i,o⟩
    ⟨word n d,word n s,f,h,z,a,i,o⟩ (4*n+11) :=
  ((forkD_ok _ _ _ _ _ _ _ _ _).seq (scratch_ok _ _ _ _ _ _ _ _ _)).mono (by omega)

theorem copyS_ok : Can copyS ⟨d,word n s,f,h,z,a,i,o⟩
    ⟨word n d,word n s,f,h,z,a,i,o⟩ (4*n+11) :=
  ((forkS_ok _ _ _ _ _ _ _ _ _).seq (resave_ok _ _ _ _ _ _ _ _ _)).mono (by omega)

theorem swapD_ok (r : ℕ) : Can swapD ⟨word n (word r d),s,f,h,z,a,i,o⟩
    ⟨word r (word n d),s,f,h,z,a,i,o⟩ (4*n+4*r+23) :=
  ((save_ok _ _ _ _ _ _ _ _ _).seq ((toFold_ok _ _ _ _ _ _ _ _ _).seq
    ((restore_ok _ _ _ _ _ _ _ _ _).seq (fromFold_ok _ _ _ _ _ _ _ _ _)))).mono (by omega)

end Hazard.Machine.Binary
