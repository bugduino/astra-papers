import GraphBits

/-!
The actual per-list construction of Study 003. A Job stores addresses,
not real coordinates. Each occurrence of an auxiliary stores a single
pair of addresses reused in its three links and all literal rows.
-/
namespace Study003.Graph
noncomputable section
open Classical
open Study003.Orders
open Study003.Link

variable {U ι : Type}

inductive Shape (U ι : Type) where
  | one (A : Ports U) (x : Atom ι)
  | two (A B : Ports U) (x y : Atom ι)
  | three (A B C D : Ports U) (x y z : Atom ι)

structure Job (U ι : Type) where
  r : U
  q : U
  shape : Shape U ι

inductive Cmd (U ι : Type) where
  | entry (r q : U) (i : ι)
  | aux (r q : U) (A : Ports U) (xs : List (Atom ι))

def Job.commands : Job U ι → List (Cmd U ι)
  | ⟨r,q,.one A x⟩ =>
    [.entry r q x.var, .aux r q A [x]]
  | ⟨r,q,.two A B x y⟩ =>
    [.entry r q x.var, .entry r q y.var, .aux r q A [x,y], .aux r q B [x.neg,y.neg]]
  | ⟨r,q,.three A B C D x y z⟩ =>
    [.entry r q x.var, .entry r q y.var, .entry r q z.var, .aux r q A [x,y,z],
      .aux r q B [x.neg,y.neg], .aux r q C [x.neg,z.neg], .aux r q D [y.neg,z.neg]]

def Job.block (f : U → ℝ) : Job U ι → Block ι
  | ⟨r,q,.one A x⟩ => ⟨f r, f q, .one (pairAt f A) x⟩
  | ⟨r,q,.two A B x y⟩ => ⟨f r, f q, .two (pairAt f A) (pairAt f B) x y⟩
  | ⟨r,q,.three A B C D x y z⟩ =>
    ⟨f r, f q, .three (pairAt f A) (pairAt f B) (pairAt f C) (pairAt f D) x y z⟩

def Cmd.item (f : U → ℝ) : Cmd U ι → Item ι
  | .entry r q i => .entry (f r) (f q) i
  | .aux r q A xs => .aux (f r) (f q) (pairAt f A) xs

theorem job_items (f : U → ℝ) (js : List (Job U ι)) :
    (js.flatMap Job.commands).map (Cmd.item f) = (js.map (Job.block f)).flatMap Block.items := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatMap_cons]
    obtain ⟨r,q,shape⟩ := j
    cases shape <;> rfl

/-- P denotes the intermediate path pairs, numbered from zero.
The path begins at S and ends at the separate pair Z. -/
def arcs (T : ι → Ports U) (s : ι) (P : ℕ → Ports U) (Z : Ports U) :
    ℕ → List (Cmd U ι) → List (Arc U)
  | _, [] => [⟨.D, Z, T s⟩]
  | n, .entry r q i :: cs =>
    ⟨.L r, P n, T i⟩ :: ⟨.R q, P (n+1), T i⟩ :: arcs T s P Z (n+2) cs
  | n, .aux r q A _ :: cs =>
    ⟨.L r, P n, A⟩ :: ⟨.R q, P (n+1), A⟩ :: ⟨.D, P (n+2), A⟩ :: arcs T s P Z (n+3) cs

def occurrences (T : ι → Ports U) (A : Ports U) (r q : U) (xs : List (Atom ι)) : Rows U :=
  xs.flatMap fun x => sixRows A (T x.var) x.positive r q

def extras (T : ι → Ports U) : List (Cmd U ι) → Rows U
  | [] => []
  | .entry _ _ _ :: cs => extras T cs
  | .aux r q A xs :: cs => occurrences T A r q xs ++ extras T cs

def build (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U) (Z : Ports U)
    (js : List (Job U ι)) : Rows U :=
  let cs := js.flatMap Job.commands
  pathRows S (arcs T s P Z 0 cs) ++ extras T cs

theorem finish_arcs (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (n : ℕ) (cs : List (Cmd U ι)) :
    finish S (arcs T s P Z n cs) = Z := by
  induction cs generalizing n S with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [arcs, finish, ih]

def readVars (f g : U → ℝ) (T : ι → Ports U) (σ : ι → Bool) : Prop :=
  ∀ i, pairAt g (T i) = readPair (pairAt f (T i)) (σ i)

def pairs (f : U → ℝ) (T : ι → Ports U) (i : ι) : Pair := pairAt f (T i)

theorem literal_rows {f g : U → ℝ} (hg : ∀ u, g u ≤ 1) {T : ι → Ports U}
    {σ : ι → Bool} (hv : readVars f g T σ) {A : Ports U} {b : Bool}
    (ha : pairAt g A = readPair (pairAt f A) b) {r q : U}
    (hr : g r = f r) (hq : g q = f q) (x : Atom ι) :
    eval g (sixRows A (T x.var) x.positive r q) =
      literalValue (pairAt f A) (f r) (f q) b (x.lit (pairs f T) σ) := by
  rw [six_eval g hg, hr,hq, literalValue, ← ha]
  obtain ⟨i,pos⟩ := x
  have he := hv i
  cases pos <;> simp only [Atom.lit, Literal.tau, pairs, ← he, Bool.false_eq_true,
    if_true, if_false, Link.flip] <;> rfl

theorem occurrence_rows {f g : U → ℝ} (hg : ∀ u, g u ≤ 1) {T : ι → Ports U}
    {σ : ι → Bool} (hv : readVars f g T σ) {A : Ports U} {b : Bool}
    (ha : pairAt g A = readPair (pairAt f A) b) {r q : U}
    (hr : g r = f r) (hq : g q = f q) (xs : List (Atom ι)) :
    eval g (occurrences T A r q xs) =
      clauseProduct (pairAt f A) (f r) (f q) b (asLits (pairs f T) σ xs) := by
  unfold occurrences
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, eval_append, literal_rows hg hv ha hr hq, ih]
    rfl

def auxCount : List (Cmd U ι) → ℕ
  | [] => 0
  | .entry _ _ _ :: cs => auxCount cs
  | .aux _ _ _ _ :: cs => auxCount cs + 1

/-- All access conditions refer to vertex coordinates, independently of any
weight or signed expression. -/
def reads (f g : U → ℝ) : (cs : List (Cmd U ι)) → Bits (auxCount cs) → Prop
  | [], _ => True
  | .entry r q _ :: cs, bs => g r = f r ∧ g q = f q ∧ reads f g cs bs
  | .aux r q A _ :: cs, bs =>
      g r = f r ∧ g q = f q ∧ pairAt g A = readPair (pairAt f A) (headBit bs) ∧
        reads f g cs (remaining bs)

def runSteps (f : U → ℝ) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (σ : ι → Bool) : ℕ → (cs : List (Cmd U ι)) →
    Bits (auxCount cs) → List Step
  | _, [], _ => [⟨.D, pairAt f Z, pairAt f (T s), σ s⟩]
  | n, .entry r q i :: cs, bs =>
    entrySteps (f r) (f q) (pairAt f (P n)) (pairAt f (P (n+1))) (pairAt f (T i)) (σ i) ++
      runSteps f T s P Z σ (n+2) cs bs
  | n, .aux r q A _ :: cs, bs =>
    auxSteps (f r) (f q) (pairAt f (P n)) (pairAt f (P (n+1))) (pairAt f (P (n+2)))
      (pairAt f A) (headBit bs) ++ runSteps f T s P Z σ (n+3) cs (remaining bs)

def auxProduct (f : U → ℝ) (T : ι → Ports U) (σ : ι → Bool) :
    (cs : List (Cmd U ι)) → Bits (auxCount cs) → ℝ
  | [], _ => 1
  | .entry _ _ _ :: cs, bs => auxProduct f T σ cs bs
  | .aux r q A xs :: cs, bs =>
    clauseProduct (pairAt f A) (f r) (f q) (headBit bs) (asLits (pairs f T) σ xs) *
      auxProduct f T σ cs (remaining bs)

theorem extras_eval {f g : U → ℝ} (hg : ∀ u, g u ≤ 1) {T : ι → Ports U}
    {σ : ι → Bool} (hv : readVars f g T σ) {cs : List (Cmd U ι)}
    {bs : Bits (auxCount cs)} (hr : reads f g cs bs) :
    eval g (extras T cs) = auxProduct f T σ cs bs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | entry r q i => exact ih hr.2.2
    | aux r q A xs =>
      rw [extras, eval_append, auxProduct, occurrence_rows hg hv hr.2.2.1 hr.1 hr.2.1,
        ih hr.2.2.2]

private theorem head_push {n : ℕ} (b : Bool) (x : Bits n) : headBit (pushBit b x) = b := by
  simp [headBit,pushBit]

private theorem rem_push {n : ℕ} (b : Bool) (x : Bits n) : remaining (pushBit b x) = x := by
  simp [remaining,pushBit]

theorem sum_aux (test : Test) (S : Ports U) (f : U → ℝ) (T : ι → Ports U) (s : ι)
    (P : ℕ → Ports U) (Z : Ports U) (σ : ι → Bool) (n : ℕ) (pre : List Step)
    (cs : List (Cmd U ι)) :
    (∑ bs : Bits (auxCount cs),
      pathSum test (pairAt f S) (pre ++ runSteps f T s P Z σ n cs bs) *
        auxProduct f T σ cs bs) =
    expanded test (pairAt f S) (pairs f T) s (pairs f P) (pairAt f Z) σ n pre
      (cs.map (Cmd.item f)) := by
  induction cs generalizing n pre with
  | nil =>
    simp only [auxCount, runSteps, auxProduct, mul_one, List.map_nil, expanded]
    rw [Fintype.sum_unique]
    rfl
  | cons c cs ih =>
    cases c with
    | entry r q i =>
      simp only [List.map_cons, Cmd.item, expanded, runSteps, auxProduct, ← List.append_assoc]
      exact ih (n+2) _
    | aux r q A xs =>
      simp only [List.map_cons, Cmd.item, expanded, auxCount]
      rw [bit_sum, ← ih (n+3), ← ih (n+3), Finset.mul_sum, Finset.mul_sum]
      simp only [runSteps, auxProduct, head_push, rem_push, ← List.append_assoc]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
        simp only [pairs, mul_left_comm, mul_assoc]

abbrev Fibre (f : U → ℝ) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U) (Z : Ports U)
    (cs : List (Cmd U ι)) (m : ℕ) :=
  (σ : ι → Bool) → (bs : Bits (auxCount cs)) →
    Bits ((runSteps f T s P Z σ 0 cs bs).length + 1) → Label U m

/-- Conditions for an assignment of upper labels to read off all bits.
These are coordinate identities. They never assume a product identity. -/
structure ReadsLabels (S : Ports U) (f : U → ℝ) (T : ι → Ports U) (s : ι)
    (P : ℕ → Ports U) (Z : Ports U) (cs : List (Cmd U ι)) {m : ℕ}
    (y : Fibre f T s P Z cs m) : Prop where
  vars : ∀ σ bs is, readVars f (coord (y σ bs is)) T σ
  aux : ∀ σ bs is, reads f (coord (y σ bs is)) cs bs
  first : ∀ σ bs is, pairAt (coord (y σ bs is)) S = readPair (pairAt f S) (headBit is)
  path : ∀ σ bs is, Aligned (coord (y σ bs is)) (arcs T s P Z 0 cs)
    (runSteps f T s P Z σ 0 cs bs) (remaining is)

/-- For each fixed set of real coordinates, the actual two-level endpoint sum
over all independent variable, auxiliary and path bits equals orientationSum. -/
theorem sum_build [Fintype U] [Fintype ι] {m : ℕ} (hm : 0 < m) (test : Test)
    {S : Ports U} {f : U → ℝ} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U} {Z : Ports U}
    (js : List (Job U ι)) {y : Fibre f T s P Z (js.flatMap Job.commands) m}
    (hy : ReadsLabels S f T s P Z (js.flatMap Job.commands) y) :
    (∑ σ, ∑ bs, ∑ is, endpoint test (Rel (build S T s P Z js)) (y σ bs is) (Z false) (Z true)) =
      orientationSum test (pairAt f S) (pairs f T) s (pairs f P) (pairAt f Z)
        (js.map (Job.block f)) := by
  rw [orientationSum, ← job_items f js]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← sum_aux]
  apply Finset.sum_congr rfl
  intro bs _
  have he (is : Bits ((runSteps f T s P Z σ 0 (js.flatMap Job.commands) bs).length + 1)) :
      eval (coord (y σ bs is)) (extras T (js.flatMap Job.commands)) =
        auxProduct f T σ (js.flatMap Job.commands) bs := by
    have hg (u : U) : coord (y σ bs is) u ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mpr
        (Nat.cast_le.mpr ((y σ bs is).val u).isLt.le)
    exact extras_eval hg (hy.vars σ bs is) (hy.aux σ bs is)
  have e := endpoint_path_sum test hm S _ _ (pairAt f S)
    (runSteps f T s P Z σ 0 (js.flatMap Job.commands) bs) (y σ bs) _
    (hy.first σ bs) (hy.path σ bs) he
  rw [finish_arcs] at e
  exact e

/-- The factor and the gap are exactly those in LinkAssembly. -/
theorem build_gap [Fintype U] [Fintype ι] {m : ℕ} (hm : 0 < m) (test : Test)
    {S : Ports U} {f : U → ℝ} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U} {Z : Ports U}
    (js : List (Job U ι)) {y : Fibre f T s P Z (js.flatMap Job.commands) m}
    (hy : ReadsLabels S f T s P Z (js.flatMap Job.commands) y)
    (hg : GoodPath (pairAt f S) (schedule (pairs f T) s (pairs f P) (pairAt f Z)
      (js.map (Job.block f)))) :
    (∑ σ, ∑ bs, ∑ is, endpoint test (Rel (build S T s P Z js)) (y σ bs is) (Z false) (Z true)) =
      factor test (pairAt f S) (pairs f T) s (pairs f P) (pairAt f Z) (js.map (Job.block f)) *
        gap s (js.map (Job.block f)) := by
  rw [sum_build hm test js hy, orientation_sum test hg]

#print axioms Study003.Graph.literal_rows
#print axioms Study003.Graph.extras_eval
#print axioms Study003.Graph.sum_aux
#print axioms Study003.Graph.sum_build
#print axioms Study003.Graph.build_gap

end
end Study003.Graph
