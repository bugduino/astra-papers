import KeyProgram

/-!
Run the generator with a counter for the work of looking up previously
built states. Each signed input template is prepared once for each
pair of reports. The numeric counter does not charge for evaluating the
resolver itself or for copying templates into the new circuit.
-/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public

abbrev Bill (I : Type) := Gen I × ℕ
variable {I C U V T : Type} {m k b n : ℕ}

def joinBill (v : Bool) (f : T → Bill I) : List T → Bill I
  | [] => (constant (!v),0)
  | j::js =>
    let a := f j
    let r := joinBill v f js
    (binary v a.1 r.1,a.2+r.2)

theorem join_gen (v : Bool) (f : T → Bill I) (js : List T) :
    (joinBill v f js).1 = many v (fun j => (f j).1) js := by
  induction js <;> simp [joinBill,many, *]

theorem join_cap (v : Bool) (f : T → Bill I) (js : List T) (c : ℕ)
    (h : ∀ t, (f t).2 ≤ c) :
    (joinBill v f js).2 ≤ js.length*c := by
  induction js with
  | nil => simp [joinBill]
  | cons j js ih =>
    rw [joinBill,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h j)

def pairBill (js : List T) (f : T → T → Bill I) :=
  joinBill true (fun j => joinBill false (f j) js) js

theorem pair_gen (js : List T) (f : T → T → Bill I) :
    (pairBill js f).1 = both js (fun i j => (f i j).1) := by
  simp only [pairBill,both,join_gen]

theorem pair_cap (js : List T) (f : T → T → Bill I) (c r : ℕ)
    (len : js.length ≤ r) (h : ∀ i j, (f i j).2 ≤ c) :
    (pairBill js f).2 ≤ r^2*c := by
  rw [sq,mul_assoc]
  refine (join_cap _ _ _ (r*c) ?_).trans (Nat.mul_le_mul_right _ len)
  intro j
  exact (join_cap _ _ _ _ (h j)).trans (Nat.mul_le_mul_right _ len)

def getBill (l : Slots Digits) (x : Digits) : Bill I :=
  let t := scan x l
  let g : Gen I := match t.1 with
    | none => constant false
    | some i => use i
  (g,t.2)

def moveBill (p : Plan I C U V) (old : C) (i : I) (owner : Color)
    (f : C → Bill I) :=
  pairBill p.first fun x y => pairBill p.second fun a d =>
    match p.resolve old i owner x y a d with
    | .inl v => (constant v,0)
    | .inr c => f c

theorem move_gen (p : Plan I C U V) (old : C) (i : I) (owner : Color)
    (f : C → Bill I) :
    (moveBill p old i owner f).1 = move p old i owner (fun c => (f c).1) := by
  simp only [moveBill,pair_gen,move]
  apply congrArg (both p.first)
  funext x y
  apply congrArg (both p.second)
  funext a d
  cases p.resolve old i owner x y a d <;> rfl

theorem move_cap (p : Plan I C U V) (old : C) (i : I) (owner : Color)
    (f : C → Bill I) (c : ℕ) (sm : p.Small b) (h : ∀ j, (f j).2 ≤ c) :
    (moveBill p old i owner f).2 ≤ msgSlots b ^ 2 * (msgSlots b ^ 2 * c) := by
  refine pair_cap _ _ _ _ sm.1 fun x y => pair_cap _ _ _ _ sm.2 fun z t => ?_
  cases p.resolve old i owner x y z t with
  | inl => exact Nat.zero_le _
  | inr j => exact h j

def bank (f : Fin n → Bool → Bill (Fin n)) :=
  List.ofFn fun i : Fin n => (f i false,f i true)

def prepareCopy (src : Mem (Fin n)) (f : Fin n → Bool → Bill (Fin n)) : Bill (Fin n) :=
  let table := bank f
  let atInput := fun (i : Fin n) (a : Bool) =>
    let r := table[i.val]?.getD ((constant false,0),(constant false,0))
    if a then r.2.1 else r.1.1
  (replicateNet src atInput,(table.map fun r => r.1.2+r.2.2).sum)

theorem copy_gen (src : Mem (Fin n)) (f : Fin n → Bool → Bill (Fin n)) :
    (prepareCopy src f).1 = replicateNet src (fun i a => (f i a).1) := by
  unfold prepareCopy
  dsimp only
  apply congrArg (replicateNet src)
  funext i a
  cases a <;> simp [bank,List.getElem?_ofFn,i.isLt]

theorem copy_cap (src : Mem (Fin n)) (f : Fin n → Bool → Bill (Fin n)) (c : ℕ)
    (h : ∀ i a, (f i a).2 ≤ c) :
    (prepareCopy src f).2 ≤ n*(c+c) := by
  refine (List.sum_le_card_nsmul _ (c+c) ?_).trans ?_
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact Nat.add_le_add (h i false) (h i true)
  · simp [bank]

variable [DecidableEq C]

def litBill (cs : List C) (p : Plan (Fin n) C U V)
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) (r : Pair k) (i : Fin n) (a : Bool) : Bill (Fin n) :=
  let z := decode cs p.start m k x
  let c := combine block p.color z.1
  if c i = .U then
    let s := !a
    let work := if 0 < remaining z.2 s then
        moveBill p (z.1 (block i)) i (paint s)
          (fun new => getBill l (update x (block i).val (cs.idxOf new) s))
      else (constant (!s),0)
    (binary s work.1 (input i a),work.2)
  else
    let j := key hash c i
    (binary j.1 (parity (rest (List.finRange n) hash c i) (twist (r (!j.1) j) a)) (input i a),0)

def stageBill (cs : List C) (p : Plan (Fin n) C U V) (src : Mem (Fin n))
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) :=
  pairBill (reports k) fun a b => prepareCopy src
    (litBill cs p hash block l x (fun v => if v then a else b))

theorem stage_gen (cs : List C) (p : Plan (Fin n) C U V) (src : Mem (Fin n))
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) :
    (stageBill cs p src hash block l x).1 =
      stage cs p src (List.finRange n) (reports k) hash block l x := by
  simp only [stageBill,pair_gen,copy_gen,stage]
  apply congrArg (both (reports k))
  funext a b
  apply congrArg (replicateNet src)
  funext i v
  simp only [litBill,literalCode]
  split
  · split
    · rw [move_gen]; rfl
    · rfl
  · rfl

def litTime (b c : ℕ) := msgSlots b ^ 2 * (msgSlots b ^ 2 * c)
def stageTime (n k b c : ℕ) := (2^(2*k))^2*(n*(litTime b c+litTime b c))

theorem lit_cap (cs : List C) (full : ∀ c, c ∈ cs) (p : Plan (Fin n) C U V) (sm : p.Small b)
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : State m C k) (r : Pair k) (i : Fin n) (a : Bool)
    (c : ℕ) (cap : scanTime l.length (m+2) (k+cs.length) ≤ c) :
    (litBill cs p hash block l (encode cs x) r i a).2 ≤ litTime b c := by
  simp only [litBill]
  split
  · split
    · refine move_cap _ _ _ _ _ _ sm fun new => ?_
      dsimp only [getBill]
      have h := update_eq cs x block i new (!a)
      rw [h]
      exact (scan_key cs full _ _).trans cap
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem stage_cap (cs : List C) (full : ∀ c, c ∈ cs) (p : Plan (Fin n) C U V)
    (sm : p.Small b) (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : State m C k) (c : ℕ)
    (cap : scanTime l.length (m+2) (k+cs.length) ≤ c) :
    (stageBill cs p src hash block l (encode cs x)).2 ≤ stageTime n k b c :=
  pair_cap _ _ _ _ (reports_size k) fun _ _ => copy_cap _ _ _ fun i a =>
    lit_cap cs full p sm hash block l x _ i a _ cap

#print axioms stage_gen
#print axioms stage_cap

end Hazard.Build.Direct.Flat
