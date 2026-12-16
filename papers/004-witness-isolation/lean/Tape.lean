import Combine

/-! A deterministic one-tape verifier with a finite control and binary,
two-way infinite tape. The head begins between the input and witness.
Each word is recorded outward, in pairs 1b, with a zero terminator.
Every transition writes one bit and moves one square. -/
namespace Iso.Tape
noncomputable section

structure State (Q : Type) where
  control : Q
  head : Bool
  side : Bool → ℕ → Bool

structure Machine (Q : Type) where
  start : Q
  next : Q → Bool → Q
  write : Q → Bool → Bool
  move : Q → Bool → Bool
  final : Q → Bool

variable {Q X : Type}

def push (b : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | j+1 => x j

def advance (M : Machine Q) (c : State Q) : State Q :=
  let d := M.move c.control c.head
  let b := M.write c.control c.head
  ⟨M.next c.control c.head, c.side d 0, fun e j =>
    if d = e then c.side e (j+1) else push b (c.side e) j⟩

def run (M : Machine Q) (x : State Q) : ℕ → State Q
  | 0 => x
  | t+1 => advance M (run M x t)

def track {n : ℕ} (x : V (Fin n)) (j : ℕ) : Bool :=
  if h : j/2 < n then if j%2 = 0 then true else x ⟨j/2,h⟩ else false

def initial {n w : ℕ} (M : Machine Q) (x : V (Fin n) × V (Fin w)) : State Q :=
  ⟨M.start,false,fun e => if e then track x.2 else track x.1⟩

def verify {n w : ℕ} (M : Machine Q) (t : ℕ) (x : V (Fin n) × V (Fin w)) :=
  M.final (run M (initial M x) t).control

variable [Fintype Q] [DecidableEq Q] {A : Bank X} (c : X → State Q)

def visible (c : X → State Q) (k : ℕ) : Bank X :=
  both (ports (fun x i => decide ((c x).control = i)))
    (both (single (fun x => (c x).head))
      (ports (fun x (p : Bool × Fin k) => (c x).side p.1 p.2.val)))

omit [Fintype Q] in
theorem start {n w k : ℕ} (M : Machine Q) :
    Net (reads (Fin n) (Fin w)) 0 (visible (initial M) k) := by
  apply Net.route
  rintro _ (⟨i,rfl⟩|he|⟨⟨e,j⟩,rfl⟩)
  · exact .inr ⟨decide (M.start=i),rfl⟩
  · exact .inr ⟨false,he⟩
  · cases e
    · simp only [initial,Bool.false_eq_true,if_false,track]
      split
      · split
        · exact .inr ⟨true,rfl⟩
        · exact .inl (.inl ⟨_,rfl⟩)
      · exact .inr ⟨false,rfl⟩
    · simp only [initial,if_true,track]
      split
      · split
        · exact .inr ⟨true,rfl⟩
        · exact .inl (.inr ⟨_,rfl⟩)
      · exact .inr ⟨false,rfl⟩

def controlCost (q : ℕ) := q*2*(1+1+1+1)+1

theorem control (k : ℕ) (g : Q → Bool → Bool) :
    Sig (visible c k) (controlCost (Fintype.card Q))
      (fun x => g (c x).control (c x).head) := by
  let B := visible c k
  let f (i : Q × Bool) (x : X) :=
    decide ((c x).control = i.1) && ((decide ((c x).head = i.2)) && g i.1 i.2)
  have he (i : Q × Bool) : Sig B (1+1) (f i) := by
    have q : Sig B 0 (fun x => decide ((c x).control = i.1)) := wire (.inl ⟨i.1,rfl⟩)
    have h : Sig B 0 (fun x => (c x).head) := wire (.inr (.inl rfl))
    exact q.two (h.two (fixed B i.2) (fun b b' => decide (b=b') && g i.1 b')) and
  have hh : (fun x => g (c x).control (c x).head) =
      fun x => decide (∃ i, f i x = true) := by
    funext x
    simp [f]
  rw [hh]
  simpa only [Fintype.card_prod,Fintype.card_bool,controlCost] using any_signals f he

end
end Iso.Tape
