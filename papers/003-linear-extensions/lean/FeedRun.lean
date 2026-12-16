import FeedSweep

/-! A finite-control program may ask for the next bit or change its
registers without advancing the input. All branches use one clock. -/
namespace Study003.Feed
open Blocks Sweep Tape Gates
variable {Q I : Type} {k : ℕ} (p : Port Q I)

inductive Run : Q → Stacks I → List Bool → ℕ → List Bool → Prop
  | done {q} {x : Stacks I} {a : List Bool} : p.stop q = some (a[0]?.getD false) →
      x p.output = a → Run q x [] 0 a
  | work {q x xs t a} : p.stop q = none → p.pull q = false →
      Run ((core p false).tick (q,x)).1 ((core p false).tick (q,x)).2 xs t a →
      Run q x xs (t+1) a
  | read {q x b xs t a} : p.stop q = none → p.pull q = true →
      Run ((core p b).tick (q,x)).1 ((core p b).tick (q,x)).2 xs t a →
      Run q x (b::xs) (t+1) a

variable (e : Alphabet (Cell (Column I)) k) (hk : 0 < k) (z : e.blank = .boundary)

theorem wait (b : Bool) (t : ℕ) (u : ℤ → Letter k) :
    (step (unit p e hk))^[t] ⟨.halt b,u⟩ = ⟨.halt b,u⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [step,unit,act,Dir.z,add_zero]
    congr 1
    funext i
    split
    · subst i; rfl
    · rfl

theorem holding {q : Q} {j : Fin k} {a : Bool} (h : p.stop q = some a)
    (u : ℤ → Letter k) :
    step (unit p e hk) ⟨.enter q j,u⟩ = ⟨.halt a,u⟩ := by
  simp only [step,unit,act,h,Dir.z,add_zero]
  congr 1
  funext i
  split
  · subst i; rfl
  · rfl

theorem idle {q : Q} {j : Fin k} (h : p.stop q = none) (g : p.pull q = false)
    (u : ℤ → Letter k) :
    step (unit p e hk) ⟨.enter q j,u⟩ = ⟨.give q j false,u⟩ := by
  simp only [step,unit,act,h,g,Bool.false_eq_true,if_false,Dir.z,add_zero]
  congr 1
  funext i
  split
  · subst i; rfl
  · rfl

def fuel (n : ℕ) := 4*n+10

def place (q : Q) (j : Fin k) (d : ℕ) (u : List (Letter k)) (x : Stacks I) (h : ℕ) :=
  spot (.enter q j : Stage Q I k) (strip d u) (line e (cells x 0 h))

include z in
theorem proceed {q : Q} {j : Fin k} {u : List (Letter k)} {xs : List Bool}
    {x : Stacks I} {d h n : ℕ} {b : Bool} (hd : d ≤ n) (hh : h ≤ n)
    (fit : Fits x h) (go : p.stop q = none) (hb : p.pull q = false → b = false)
    (pack : Packed j u (if p.pull q then b::xs else xs)) :
    let r := (core p b).tick (q,x)
    ∃ (j' : Fin k) (d' t : ℕ) (u' : List (Letter k)),
      d' ≤ d+1 ∧ t ≤ fuel n ∧ Packed j' u' xs ∧
        (step (unit p e hk))^[t] (place e q j d u x h) = place e r.1 j' d' u' r.2 (h+1) := by
  dsimp only
  unfold fuel
  cases g : p.pull q with
  | false =>
    rw [g,if_neg (by decide)] at pack
    obtain rfl := (hb g).symm
    refine ⟨j,d,2*h+3+1,u,by omega,by omega,pack,?_⟩
    rw [Function.iterate_succ_apply]
    have H : step (unit p e hk) (place e q j d u x h) =
        spot (.give q j false) (strip d u) (line e (cells x 0 h)) := idle _ _ _ go g _
    rw [H]
    exact advance _ _ _ z _ _ _ _ _ _ fit
  | true =>
    rw [g,if_pos rfl] at pack
    obtain ⟨i,f,r,df,pr,eq⟩ := fetch p e hk (v:=line e (cells x 0 h)) d go g pack
    refine ⟨i,f,(2*h+3)+(2*d+6),r,df,by omega,pr,?_⟩
    rw [Function.iterate_add_apply,place,eq]
    exact advance _ _ _ z _ _ _ _ _ _ fit

def extract (l : Letter k) :=
  match e.get l with
  | .data x => x p.output
  | _ => none

include z in
theorem inspect {q : Q} {j : Fin k} {u : List (Letter k)} {d h : ℕ} {x : Stacks I}
    (fit : Fits x h) (i : ℕ) :
    extract p e ((place e q j d u x h).tape i) = (x p.output)[i]? := by
  change extract p e ((line e (cells x 0 h))[i]?.getD zero) = _
  by_cases hi : i < h
  · rw [line,List.getElem?_map,cells_at _ _ _ hi,zero_add]
    change extract p e (e.put (.data (col x i))) = _
    rw [extract,e.read]
    rfl
  · rw [List.getElem?_eq_none (by simp [line,cells_length]; omega),
      List.getElem?_eq_none ((fit p.output).trans (by omega))]
    have g : e.get zero = .boundary := by rw [show zero = e.put e.blank from e.zero.symm,e.read,z]
    simp only [Option.getD_none,extract,g]

def captured (v : Scene (Stage Q I k) k) (s : List Bool) :=
  v.state = .halt (s[0]?.getD false) ∧ ∀ i : ℕ, extract p e (v.tape i) = s[i]?

include z in
theorem run {q : Q} {xs : List Bool} {x : Stacks I} {m : ℕ} {a : List Bool}
    (proof : Run p q x xs m a) {n d h t : ℕ} {j : Fin k} {u : List (Letter k)}
    (hd : d+m ≤ n) (hh : h+m ≤ n) (fit : Fits x h)
    (pack : Packed j u xs) (cap : m*fuel n + 1 ≤ t) :
    captured p e ((step (unit p e hk))^[t] (place e q j d u x h)) a := by
  induction proof generalizing j u t d h with
  | @done q x a stop out =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Function.iterate_succ_apply]
      have H : step (unit p e hk) (place e q j d u x h) =
          ⟨.halt (a[0]?.getD false),(place e q j d u x h).tape⟩ := holding _ _ _ stop _
      rw [H,wait,← out]
      exact ⟨rfl,inspect p e z (q:=q) (j:=j) (d:=d) (u:=u) fit⟩
  | @work q x xs m a go g _ ih =>
    obtain ⟨i,f,r,w,hf,hr,hw,eq⟩ := proceed p e hk z (j:=j) (u:=u) (d:=d)
      (n:=n) (xs:=xs) (b:=false) (by omega) (by omega) fit go (fun _ => rfl) (by rwa [g,if_neg (by decide)])
    rw [Nat.succ_mul] at cap
    rw [show t = (t-r)+r by omega,Function.iterate_add_apply,eq]
    exact ih (by omega) (by omega) (taller fit _) hw (by omega)
  | @read q x b xs m a go g _ ih =>
    obtain ⟨i,f,r,w,hf,hr,hw,eq⟩ := proceed p e hk z (j:=j) (u:=u) (d:=d)
      (n:=n) (xs:=xs) (b:=b) (by omega) (by omega) fit go (by simp [g]) (by rwa [g,if_pos rfl])
    rw [Nat.succ_mul] at cap
    rw [show t = (t-r)+r by omega,Function.iterate_add_apply,eq]
    exact ih (by omega) (by omega) (taller fit _) hw (by omega)

def clock (n : ℕ) := n*fuel n+1+3

theorem poly_clock {t : ℕ → ℕ} (ht : Poly t) : Poly (fun l => clock (t l)) :=
  ((ht.mul (((Poly.const 4).mul ht).add (.const 10))).add (.const 1)).add (.const 3)

include z in
theorem finished {w : ℕ} {a : List Bool} (xs : List Bool) (x : Env w) {m n : ℕ}
    (proof : Run p p.start (fun _ => []) (input xs (List.ofFn x)) m a) (le : m ≤ n) :
    let machine := reflect (unit p e hk)
    captured p e (mirror ((step machine)^[clock n] (init machine (load xs w) x))) a := by
  dsimp only
  rw [mirror_many,clock,Function.iterate_add_apply,start]
  have H := run p e hk z proof (n:=n) (d:=0) (h:=0) (t:=n*fuel n+1)
    (by omega) (by omega) (fun _ => le_rfl) (start_packed hk _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  exact H

open scoped Classical

theorem compile [Fintype Q] [Fintype I] (w t : ℕ → ℕ) (ht : Poly t)
    (f : (xs : List Bool) → Env (w xs.length) → Bool)
    (run : ∀ xs x, ∃ m, m ≤ t xs.length ∧
        Run p p.start (fun _ => []) (input xs (List.ofFn x)) m [f xs x]) :
    ∃ (s : ℕ) (b : Machine s) (c : ℕ → ℕ), Poly c ∧
      ∀ xs x, (accepts b (c xs.length) (load xs (w xs.length)) x ↔ f xs x = true) := by
  let k := Processor.width I
  let e := Processor.code I
  let hk : 0 < k := Processor.positive
  let m := reflect (unit p e hk)
  let eq := Fintype.equivFin (State (Stage Q I k) k)
  refine ⟨_,binary m eq,_,(poly_clock ht).mul (.const (period k)),fun xs x => ?_⟩
  obtain ⟨r,h,ok⟩ := run xs x
  have H := (finished p e hk rfl xs x ok h).1
  refine (same_accepts m eq _ x _).trans ?_
  exact (iff_of_eq (congrArg (· = Stage.halt true) H)).trans (iff_of_eq (Stage.halt.injEq _ _))

end Study003.Feed
