import Gates

/-!
Serialize a shared expression as an addressed network. The compiler
uses a table of previously installed expressions. Wire numbers refer
backwards, with zero denoting the immediately preceding instruction.
Inputs and constants count as instructions. The cost measure counts
wire-label comparisons and instruction visits, charging the full length
of every table lookup. It does not bound the cost of comparing arbitrary
unshared syntax trees, or the work of obtaining the input expression.
-/
namespace Hazard.Emit
open Classical

variable {I : Type}
abbrev Table (I : Type) := List (Circuit I)

def depth : Circuit I → ℕ
  | .con _ | .inp _ => 0
  | .neg p => depth p + 1
  | .gate _ p q => depth p + depth q + 1

theorem depth_le {x y : Circuit I} (h : x ∈ y.nodes) : depth x ≤ depth y := by
  induction y with
  | con | inp => simpa [Circuit.nodes] using
      (show depth x ≤ depth _ from le_of_eq (congrArg depth (Finset.mem_singleton.mp h)))
  | neg p ih =>
    rcases Finset.mem_insert.mp h with rfl | hh
    · exact le_rfl
    · exact (ih hh).trans (Nat.le_succ _)
  | gate _ p q ih jh =>
    rcases Finset.mem_insert.mp h with rfl | hh
    · exact le_rfl
    · rw [depth]
      rcases Finset.mem_union.mp hh with a | b
      · exact le_trans (ih a) (by omega)
      · exact le_trans (jh b) (by omega)

def ready (s : Table I) : Circuit I → Prop
  | .con _ | .inp _ => True
  | .neg p => p ∈ s
  | .gate _ p q => p ∈ s ∧ q ∈ s

def ordered : Table I → Prop
  | [] => True
  | x :: s => ready s x ∧ ordered s

structure Receipt (x : Circuit I) (s : Table I) (a : Table I × ℕ) : Prop where
  ok : ordered a.1
  unique : a.1.Nodup
  haveOutput : x ∈ a.1
  first : x ∉ s → a.1.head? = some x
  keep : ∀ y ∈ s, y ∈ a.1
  only : ∀ y ∈ a.1, y ∈ s ∨ y ∈ x.nodes
  mono : s.length ≤ a.1.length
  bill : a.2 + s.length^2 ≤ a.1.length^2 + a.1.length + 1

variable (eq : Circuit I → Circuit I → Bool)

/-- A scan for a previously installed label. The table length doubles
as the sentinel for a failed lookup. -/
def lookup (x : Circuit I) : Table I → ℕ
  | [] => 0
  | y :: s => if eq x y then 0 else lookup x s + 1

variable (honest : ∀ x y, eq x y = true ↔ x = y)
include honest

theorem lookup_lt (x : Circuit I) (s : Table I) :
    lookup eq x s < s.length ↔ x ∈ s := by
  induction s with
  | nil => simp [lookup]
  | cons y s ih =>
    simp only [lookup,List.length_cons,List.mem_cons,honest]
    by_cases h : x = y <;> simp [h,ih,honest]

theorem lookup_at {T : Type} (f : Circuit I → T) (x : Circuit I) (s : Table I)
    (hx : x ∈ s) : (s.map f)[lookup eq x s]? = some (f x) := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    by_cases he : x = y
    · subst y
      simp [lookup,honest]
    · have h := ih ((List.mem_cons.mp hx).resolve_left he)
      simp [lookup,honest,he,h]

def schedule (x : Circuit I) (s : Table I) : Table I × ℕ :=
  if lookup eq x s < s.length then (s,s.length+1) else
  match x with
  | .con a => (.con a :: s,s.length+1)
  | .inp i => (.inp i :: s,s.length+1)
  | .neg p =>
    let t := schedule p s
    (.neg p :: t.1,s.length+1+t.2)
  | .gate b p q =>
    let t := schedule p s
    let u := schedule q t.1
    (.gate b p q :: u.1,s.length+1+t.2+u.2)

omit honest in
theorem hit {x : Circuit I} {s : Table I} (ho : ordered s) (hn : s.Nodup) (hx : x ∈ s) :
    Receipt x s (s,s.length+1) :=
  ⟨ho,hn,hx,fun h => (h hx).elim,fun _ h => h,fun _ h => Or.inl h,le_rfl,by dsimp; omega⟩

omit honest in
theorem leaf {x : Circuit I} {s : Table I} (ho : ordered s) (hn : s.Nodup)
    (hx : x ∉ s) (hr : ready s x) (mem : x ∈ x.nodes) :
    Receipt x s (x::s,s.length+1) := by
  refine ⟨⟨hr,ho⟩,List.nodup_cons.mpr ⟨hx,hn⟩,List.mem_cons_self,fun _ => rfl,
    fun _ h => List.mem_cons_of_mem _ h,?_,by simp,?_⟩
  · intro y h
    rcases List.mem_cons.mp h with rfl | hy
    · exact Or.inr mem
    · exact Or.inl hy
  · simp only [List.length_cons]
    rw [show (s.length+1)^2 = s.length^2 + 2*s.length+1 by ring]
    omega

theorem schedule_ok (x : Circuit I) (s : Table I) (ho : ordered s) (hn : s.Nodup) :
    Receipt x s (schedule eq x s) := by
  induction x generalizing s with
  | con a =>
    rw [schedule]
    simp only [lookup_lt eq honest]
    split
    next h => exact hit ho hn h
    next h => exact leaf ho hn h trivial (Finset.mem_singleton_self _)
  | inp i =>
    rw [schedule]
    simp only [lookup_lt eq honest]
    split
    next h => exact hit ho hn h
    next h => exact leaf ho hn h trivial (Finset.mem_singleton_self _)
  | neg p ih =>
    rw [schedule]
    simp only [lookup_lt eq honest]
    split
    next h => exact hit ho hn h
    next h =>
      have t := ih s ho hn
      have fresh : Circuit.neg p ∉ (schedule eq p s).1 := by
        intro he
        have d := depth_le ((t.only _ he).resolve_left h)
        rw [depth] at d
        omega
      refine ⟨⟨t.haveOutput,t.ok⟩,List.nodup_cons.mpr ⟨fresh,t.unique⟩,List.mem_cons_self,
        fun _ => rfl,fun _ ha => List.mem_cons_of_mem _ (t.keep _ ha),?_,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hh
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact (t.only y hh).imp_right Finset.mem_insert_of_mem
      · exact Nat.le_succ_of_le t.mono
      · simp only [List.length_cons]
        have := t.mono
        have := t.bill
        rw [show ((schedule eq p s).1.length+1)^2 = (schedule eq p s).1.length^2 +
          2*(schedule eq p s).1.length+1 by ring]
        omega
  | gate b p q ih jh =>
    rw [schedule]
    simp only [lookup_lt eq honest]
    split
    next h => exact hit ho hn h
    next h =>
      have t := ih s ho hn
      have u := jh _ t.ok t.unique
      let z := schedule eq q (schedule eq p s).1
      have fresh : Circuit.gate b p q ∉ z.1 := by
        intro he
        rcases u.only _ he with ht | hq
        · have d := depth_le ((t.only _ ht).resolve_left h)
          rw [depth] at d
          omega
        · have d := depth_le hq
          rw [depth] at d
          omega
      refine ⟨⟨⟨u.keep p t.haveOutput,u.haveOutput⟩,u.ok⟩,
        List.nodup_cons.mpr ⟨fresh,u.unique⟩,List.mem_cons_self,
        fun _ => rfl,fun _ ha => List.mem_cons_of_mem _ (u.keep _ (t.keep _ ha)),?_,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hh
        · exact Or.inr (Finset.mem_insert_self _ _)
        rcases u.only _ hh with ht | hq
        · exact (t.only _ ht).imp_right fun hp =>
            Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq))
      · exact Nat.le_succ_of_le (t.mono.trans u.mono)
      · simp only [List.length_cons]
        have := t.mono
        have := u.mono
        have := t.bill
        have := u.bill
        rw [show (z.1.length+1)^2 = z.1.length^2 + 2*z.1.length+1 by ring]
        unfold z
        omega


inductive Op (I : Type) where
  | con (v : Bool)
  | inp (i : I)
  | neg (p : ℕ)
  | gate (b : Bool) (p q : ℕ)
  deriving Repr

def Op.readyAt (n : ℕ) : Op I → Prop
  | .con _ | .inp _ => True
  | .neg p => p < n
  | .gate _ p q => p < n ∧ q < n

def valid : List (Op I) → Prop
  | [] => True
  | op :: t => op.readyAt t.length ∧ valid t

def readLine (r : List (Option Bool)) (n : ℕ) : Option Bool := r[n]?.join

def step (w : Word I) (r : List (Option Bool)) : Op I → Option Bool
  | .con b => some b
  | .inp i => w i
  | .neg p => (readLine r p).map Bool.not
  | .gate b p q => ternary b (readLine r p) (readLine r q)

def play (w : Word I) : List (Op I) → List (Option Bool)
  | [] => []
  | op :: t =>
    let r := play w t
    step w r op :: r

def signal (code : List (Op I)) (w : Word I) : Option Bool := (play w code).head?.join

def write (s : Table I) : Circuit I → Op I
  | .con a => .con a
  | .inp i => .inp i
  | .neg p => .neg (lookup eq p s)
  | .gate b p q => .gate b (lookup eq p s) (lookup eq q s)

def number : Table I → List (Op I) × ℕ
  | [] => ([],0)
  | x :: s =>
    let out := number s
    (write eq s x :: out.1,out.2+2*s.length+1)

theorem write_ok (s : Table I) (x : Circuit I) (hx : ready s x) (w : Word I) :
    (write eq s x).readyAt s.length ∧
    step w (s.map (fun y => y.run w)) (write eq s x) = x.run w := by
  have get (p : Circuit I) (hp : p ∈ s) :
      readLine (s.map (fun y => y.run w)) (lookup eq p s) = p.run w := by
    unfold readLine
    rw [lookup_at eq honest _ _ _ hp]
    rfl
  cases x with
  | con | inp => exact ⟨trivial,rfl⟩
  | neg p =>
    refine ⟨(lookup_lt eq honest _ _).mpr hx,?_⟩
    rw [write,step,get p hx,Circuit.run]
  | gate b p q =>
    refine ⟨⟨(lookup_lt eq honest _ _).mpr hx.1,(lookup_lt eq honest _ _).mpr hx.2⟩,?_⟩
    rw [write,step,get p hx.1,get q hx.2,Circuit.run]

theorem number_ok (s : Table I) (ho : ordered s) :
    valid (number eq s).1 ∧ (number eq s).1.length = s.length ∧
    (number eq s).2 = s.length^2 ∧
    ∀ w, play w (number eq s).1 = s.map (fun y => y.run w) := by
  induction s with
  | nil => exact ⟨trivial,rfl,rfl,fun _ => rfl⟩
  | cons x s ih =>
    obtain ⟨hs,sz,bill,h⟩ := ih ho.2
    rw [number]
    refine ⟨⟨?_,hs⟩,?_,?_,?_⟩
    · rw [sz]
      exact (write_ok eq honest s x ho.1 (fun _ => none)).1
    · exact congrArg Nat.succ sz
    · simp only [bill,List.length_cons]
      ring
    · intro w
      simp only [play,h,List.map_cons,(write_ok eq honest s x ho.1 w).2]

def compile (x : Circuit I) : List (Op I) × ℕ :=
  let sched := schedule eq x []
  let out := number eq sched.1
  (out.1,sched.2+out.2)

/-- The generated code has no symbolic wire references. Each instruction
uses only earlier results, and every ternary evaluation is preserved.
The cost counts comparisons of wire labels, assuming a comparison oracle. -/
theorem compile_ok (x : Circuit I) :
    valid (compile eq x).1 ∧ (compile eq x).1.length ≤ x.size ∧
    (compile eq x).2 ≤ 2*x.size^2+x.size+1 ∧
    ∀ w, signal (compile eq x).1 w = x.run w := by
  have h := schedule_ok eq honest x [] trivial (by simp)
  obtain ⟨v,l,c,p⟩ := number_ok eq honest _ h.ok
  let t := (schedule eq x []).1
  have sub : t.toFinset ⊆ x.nodes := by
    intro y hy
    exact (h.only _ (List.mem_toFinset.mp hy)).resolve_left (by simp)
  have length : (schedule eq x []).1.length ≤ x.size := by
    rw [← List.toFinset_card_of_nodup h.unique]
    exact Finset.card_le_card sub
  refine ⟨v,l.le.trans length,?_,?_⟩
  · have := Nat.pow_le_pow_left length 2
    have bill := h.bill
    simp only [compile,c]
    simp only [List.length_nil,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      add_zero] at bill
    omega
  · intro w
    have first := h.first (by simp)
    simp only [signal,compile,p,List.head?_map,first]
    rfl

omit honest in
def same [DecidableEq I] : Circuit I → Circuit I → Bool
  | .con x, .con y => decide (x = y)
  | .inp i, .inp j => decide (i = j)
  | .neg x, .neg y => same x y
  | .gate b x y, .gate c u v => decide (b = c) && same x u && same y v
  | _, _ => false

omit honest in
theorem same_spec [DecidableEq I] (x y : Circuit I) : same x y = true ↔ x = y := by
  induction x generalizing y <;> cases y <;> simp [same, *, and_assoc]

omit honest in
theorem serialize [DecidableEq I] (x : Circuit I) :
    valid (compile same x).1 ∧ (compile same x).1.length ≤ x.size ∧
    (compile same x).2 ≤ 2*x.size^2+x.size+1 ∧
    ∀ w, signal (compile same x).1 w = x.run w :=
  compile_ok same same_spec x

#print axioms schedule_ok
#print axioms number_ok
#print axioms compile_ok
#print axioms serialize

end Hazard.Emit
