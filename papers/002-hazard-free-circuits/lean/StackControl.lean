import Construction

/-! A bit machine. Each of the eight stacks has its own head. A clock
tick may inspect the eight top symbols and apply at most one edit to
each stack. Sequence dispatch and control tests also cost one tick. -/
namespace Hazard.Machine.Binary

abbrev Bits := List Bool

structure Ports (α : Type) where
  d : α  -- data
  s : α  -- saved values
  f : α  -- nested fold frames
  h : α  -- records
  z : α  -- reverse scan
  a : α  -- scratch
  i : α  -- input
  o : α  -- output

abbrev Mem := Ports Bits
abbrev Tops := Ports (Option Bool)

def heads (x : Mem) : Tops :=
  ⟨x.d.head?,x.s.head?,x.f.head?,x.h.head?,x.z.head?,x.a.head?,x.i.head?,x.o.head?⟩

inductive Edit where
  | stay | pop | push (b : Bool)

def edit : Edit → Bits → Bits
  | .stay,x => x
  | .pop,x => x.tail
  | .push b,x => b :: x

def applyEdits (e : Ports Edit) (x : Mem) : Mem :=
  ⟨edit e.d x.d,edit e.s x.s,edit e.f x.f,edit e.h x.h,edit e.z x.z,
   edit e.a x.a,edit e.i x.i,edit e.o x.o⟩

inductive Cmd where
  | act (edits : Tops → Ports Edit)
  | seq (p q : Cmd)
  | cond (test : Tops → Bool) (p q : Cmd)
  | loop (test : Tops → Bool) (body : Cmd)

infixr:61 " ;;ₛ " => Cmd.seq

abbrev PC := List Cmd
abbrev Config := PC × Mem

/-- The control list is a program counter. All its possible values
belong to a fixed finite list computed from the program below. -/
def tick : Config → Config
  | ([],m) => ([],m)
  | (.act a :: k,m) => (k,applyEdits (a (heads m)) m)
  | (.seq p q :: k,m) => (p :: q :: k,m)
  | (.cond b p q :: k,m) => ((if b (heads m) then p else q) :: k,m)
  | (.loop b p :: k,m) =>
      (if b (heads m) then p :: .loop b p :: k else k,m)

def drive : ℕ → Config → Config
  | 0,c => c
  | n+1,c => drive n (tick c)

def labels : Cmd → PC → List PC
  | .act a,k => [.act a :: k]
  | .seq p q,k => (.seq p q :: k) :: (labels p (q :: k) ++ labels q k)
  | .cond b p q,k => (.cond b p q :: k) :: (labels p k ++ labels q k)
  | .loop b p,k => (.loop b p :: k) :: labels p (.loop b p :: k)

theorem entry (p : Cmd) (k : PC) : p :: k ∈ labels p k := by
  cases p <;> simp [labels]

theorem closed (p : Cmd) (k pc : PC) (m : Mem) (h : pc ∈ labels p k) :
    (tick (pc,m)).1 = k ∨ (tick (pc,m)).1 ∈ labels p k := by
  induction p generalizing k pc m with
  | act a =>
    simp [labels] at h
    subst pc
    exact .inl rfl
  | seq p q ip iq =>
    simp only [labels,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl | hp | hq
    · exact .inr (.inr (.inl (entry _ _)))
    · rcases ip _ _ m hp with e | e
      · exact .inr (.inr (.inr (e.symm ▸ entry q k)))
      · exact .inr (.inr (.inl e))
    · exact (iq _ _ m hq).imp_right (fun e => .inr (.inr e))
  | cond b p q ip iq =>
    simp only [labels,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl | hp | hq
    · right; right
      simp only [tick]
      split
      · exact .inl (entry _ _)
      · exact .inr (entry _ _)
    · exact (ip _ _ m hp).imp_right (fun e => .inr (.inl e))
    · exact (iq _ _ m hq).imp_right (fun e => .inr (.inr e))
  | loop b p ih =>
    simp only [labels,List.mem_cons] at h ⊢
    rcases h with rfl | hp
    · simp only [tick]
      split
      · exact .inr (.inr (entry _ _))
      · exact .inl rfl
    · exact .inr (ih _ _ m hp)

def counters (p : Cmd) := [] :: labels p []

theorem finite_control (p : Cmd) (m : Mem) (n : ℕ) :
    (drive n ([p],m)).1 ∈ counters p := by
  suffices ∀ c : Config, c.1 ∈ counters p → (drive n c).1 ∈ counters p from
    this _ (List.mem_cons_of_mem _ (entry _ _))
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rintro ⟨pc,x⟩ h
    apply ih
    simp only [counters,List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact closed _ _ _ _ h

theorem drive_add (a b : ℕ) (c : Config) :
    drive (a+b) c = drive b (drive a c) := by
  induction a generalizing c with
  | zero => simp [drive]
  | succ a ih => rw [Nat.succ_add,drive,ih]; rfl

theorem halted (n : ℕ) (m : Mem) : drive n ([],m) = ([],m) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- A compositional bound on an actual run, with arbitrary continuation.
The clock is a proof witness. It is never supplied to an instruction. -/
def Can (p : Cmd) (x y : Mem) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∀ k : PC, drive n (p :: k,x) = (k,y)

namespace Can
variable {p q : Cmd} {x y z : Mem} {t u : ℕ} {b : Tops → Bool}

theorem mono (h : Can p x y t) (le : t ≤ u) : Can p x y u := by
  obtain ⟨n,l,r⟩ := h
  exact ⟨n,l.trans le,r⟩

theorem act (f : Tops → Ports Edit) (m : Mem) :
    Can (.act f) m (applyEdits (f (heads m)) m) 1 :=
  ⟨1,le_rfl,fun _ => rfl⟩

theorem seq (a : Can p x y t) (c : Can q y z u) : Can (.seq p q) x z (t+u+1) := by
  obtain ⟨n,l,r⟩ := a
  obtain ⟨m,j,s⟩ := c
  refine ⟨n+m+1,by omega,fun k => ?_⟩
  rw [drive,tick,drive_add,r,s]

theorem yes (e : b (heads x) = true) (h : Can p x y t) : Can (.cond b p q) x y (t+1) := by
  obtain ⟨n,l,r⟩ := h
  exact ⟨n+1,by omega,fun k => by rw [drive,tick,if_pos e,r]⟩

theorem no (e : b (heads x) = false) (h : Can q x y t) : Can (.cond b p q) x y (t+1) := by
  obtain ⟨n,l,r⟩ := h
  exact ⟨n+1,by omega,fun k => by rw [drive,tick,if_neg (by simp [e]),r]⟩

theorem done (e : b (heads x) = false) : Can (.loop b p) x x 1 :=
  ⟨1,le_rfl,fun k => by simp [drive,tick,e]⟩

theorem more (e : b (heads x) = true) (h : Can p x y t)
    (l : Can (.loop b p) y z u) : Can (.loop b p) x z (t+u+1) := by
  obtain ⟨n,L,r⟩ := h
  obtain ⟨m,j,s⟩ := l
  exact ⟨n+m+1,by omega,fun k => by rw [drive,tick,if_pos e,drive_add,r,s]⟩

theorem finish (h : Can p x y t) : drive t ([p],x) = ([],y) := by
  obtain ⟨n,l,r⟩ := h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [drive_add,r [],halted]
end Can

end Hazard.Machine.Binary
