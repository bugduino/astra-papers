import GraphLayout
import Orbits

/-!
Fresh upper addresses for every normalized input. Variables, auxiliaries
and path pairs use different summands. One unpaired r and q are allocated
for each row. Natural-number lookups outside the allocated ranges have
a default value to make them total.
-/
namespace Study003.Graph.Alloc
noncomputable section
open Classical
open Study003.Link
open Study003.Compiler

variable {ι : Type}

def auxLen (b : Block ι) : ℕ :=
  match b.row with
  | .one .. => 1
  | .two .. => 2
  | .three .. => 4

def pathLen (b : Block ι) : ℕ :=
  match b.row with
  | .one .. => 5
  | .two .. => 10
  | .three .. => 18

def aCount (bs : List (Block ι)) : ℕ := (bs.map auxLen).sum
def pCount (bs : List (Block ι)) : ℕ := (bs.map pathLen).sum

abbrev I (bs : List (Block ι)) := ι ⊕ Fin (aCount bs) ⊕ Fin (pCount bs + 2)
abbrev J (bs : List (Block ι)) := Fin bs.length × Bool
abbrev U (bs : List (Block ι)) := Upper (I bs) (J bs)

def named (bs : List (Block ι)) (i : I bs) : Ports (U bs) := fun b => .inl (i,b)
def T (bs : List (Block ι)) (i : ι) : Ports (U bs) := named bs (.inl i)

def path (bs : List (Block ι)) (n : ℕ) : Ports (U bs) :=
  if h : n < pCount bs + 2 then named bs (.inr (.inr ⟨n,h⟩))
  else named bs (.inr (.inr 0))

def S (bs : List (Block ι)) := path bs 0
def P (bs : List (Block ι)) (n : ℕ) := path bs (n+1)
def Z (bs : List (Block ι)) := path bs (pCount bs + 1)

def aux (bs : List (Block ι)) (n : ℕ) : Ports (U bs) :=
  if h : n < aCount bs then named bs (.inr (.inl ⟨n,h⟩)) else S bs

def cut (bs : List (Block ι)) (n : ℕ) : Ports (U bs) :=
  if h : n < bs.length then fun b => Sum.inr (⟨n,h⟩,b) else S bs

def place (bs : List (Block ι)) (j a : ℕ) (b : Block ι) : Job (U bs) ι :=
  ⟨cut bs j false, cut bs j true,
    match b.row with
    | .one _ x => .one (aux bs a) x
    | .two _ _ x y => .two (aux bs a) (aux bs (a+1)) x y
    | .three _ _ _ _ x y z =>
      .three (aux bs a) (aux bs (a+1)) (aux bs (a+2)) (aux bs (a+3)) x y z⟩

def assign (bs : List (Block ι)) : ℕ → ℕ → List (Block ι) → List (Job (U bs) ι)
  | _,_,[] => []
  | j,a,b :: rest => place bs j a b :: assign bs (j+1) (a + auxLen b) rest

def jobs (bs : List (Block ι)) := assign bs 0 0 bs
def commands (bs : List (Block ι)) := (jobs bs).flatMap Job.commands
def graph (bs : List (Block ι)) (s : ι) := build (S bs) (T bs) s (P bs) (Z bs) (jobs bs)

theorem endpoints_ne (bs : List (Block ι)) : Z bs false ≠ Z bs true := by
  simp [Z,path,named]

private theorem counts (bs xs : List (Block ι)) (j a : ℕ) :
    (assign bs j a xs).length = xs.length ∧
    auxCount ((assign bs j a xs).flatMap Job.commands) = aCount xs ∧
    2 * ((assign bs j a xs).flatMap Job.commands).length + aCount xs = pCount xs := by
  induction xs generalizing j a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b xs ih =>
    rw [assign,List.length_cons,List.length_cons,List.flatMap_cons]
    obtain ⟨hl,ha,hp⟩ := ih (j+1) (a + auxLen b)
    refine ⟨by rw [hl],?_⟩
    obtain ⟨r,q,row⟩ := b
    cases row <;>
      simp only [place,Job.commands,auxCount,aCount,pCount,List.map_cons,List.sum_cons,
        auxLen,pathLen,List.cons_append,List.nil_append,List.length_cons] at ha hp ⊢ <;> omega

theorem jobs_length (bs : List (Block ι)) : (jobs bs).length = bs.length :=
  (counts bs bs 0 0).1

theorem commands_aux (bs : List (Block ι)) : auxCount (commands bs) = aCount bs :=
  (counts bs bs 0 0).2.1

theorem commands_path (bs : List (Block ι)) :
    2 * (commands bs).length + auxCount (commands bs) = pCount bs := by
  rw [commands_aux]
  exact (counts bs bs 0 0).2.2

def Cuts (bs : List (Block ι)) (r q : U bs) : Prop :=
  ∃ j : Fin bs.length, r = .inr (j,false) ∧ q = .inr (j,true)

def Sequential (bs : List (Block ι)) : ℕ → List (Cmd (U bs) ι) → Prop
  | _, [] => True
  | a, .entry r q _ :: cs => Cuts bs r q ∧ Sequential bs a cs
  | a, .aux r q A _ :: cs => Cuts bs r q ∧ A = aux bs a ∧ Sequential bs (a+1) cs

private theorem assign_seq (bs xs : List (Block ι)) (j a : ℕ) (hj : j + xs.length ≤ bs.length) :
    Sequential bs a ((assign bs j a xs).flatMap Job.commands) := by
  induction xs generalizing j a with
  | nil => trivial
  | cons b xs ih =>
    rw [List.length_cons] at hj
    have hc : Cuts bs (cut bs j false) (cut bs j true) :=
      ⟨⟨j,by omega⟩,by simp [cut,show j < bs.length by omega]⟩
    have hr := ih (j+1) (a + auxLen b) (by omega)
    rw [assign,List.flatMap_cons]
    obtain ⟨r,q,row⟩ := b
    cases row <;>
      simp only [place,Job.commands,List.cons_append,List.nil_append,Sequential,hc,
        true_and,auxLen] at hr ⊢ <;> exact hr

theorem sequence (bs : List (Block ι)) : Sequential bs 0 (commands bs) :=
  assign_seq bs bs 0 0 (by omega)

private theorem assign_vars (bs xs : List (Block ι)) (j a : ℕ) (f : U bs → ℝ) :
    ((assign bs j a xs).map (Job.block f)).flatMap vars = xs.flatMap vars := by
  induction xs generalizing j a with
  | nil => rfl
  | cons b xs ih =>
    rw [assign,List.map_cons,List.flatMap_cons,ih,List.flatMap_cons]
    obtain ⟨r,q,row⟩ := b
    cases row <;> rfl

theorem jobs_normal {bs : List (Block ι)} (hn : Normal bs) (f : U bs → ℝ) :
    Normal ((jobs bs).map (Job.block f)) := by
  intro i
  rw [jobs,assign_vars]
  exact hn i

private theorem assign_holds (bs xs : List (Block ι)) (j a : ℕ) (f : U bs → ℝ)
    (σ : ι → Bool) : sat σ ((assign bs j a xs).map (Job.block f)) ↔ sat σ xs := by
  induction xs generalizing j a with
  | nil => rfl
  | cons b xs ih =>
    rw [assign,List.map_cons,sat_cons,ih,sat_cons]
    obtain ⟨r,q,row⟩ := b
    cases row <;> rfl

theorem jobs_gap [Fintype ι] (bs : List (Block ι)) (s : ι) (f : U bs → ℝ) :
    gap s ((jobs bs).map (Job.block f)) = gap s bs := by
  unfold gap
  refine Finset.sum_congr rfl ?_
  intro σ _
  have he := assign_holds bs bs 0 0 f σ
  unfold sat at he
  simp only [jobs,he]

#print axioms Study003.Graph.Alloc.commands_aux
#print axioms Study003.Graph.Alloc.commands_path
#print axioms Study003.Graph.Alloc.sequence
#print axioms Study003.Graph.Alloc.jobs_normal
#print axioms Study003.Graph.Alloc.jobs_gap

end
end Study003.Graph.Alloc
