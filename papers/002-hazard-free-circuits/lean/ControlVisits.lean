import DigitLiterals

/-! Charge a dispatch for every visited list cell and the end marker.
The state sweep includes constructing each table entry and each return
from recursion, even if the body contributes no gate. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor Reads ScheduleRows BinaryField.Scan
variable {I T : Type}

def choose (v : Bool) (f : T → Work I) : List T → Work I
  | [] => fun s => (constant (!v) s,1)
  | j::js => fun s =>
    let a := f j s
    let r := choose v f js a.1.1
    let t := r.1.1
    ((.gate v (dist t a.1.2) (dist t r.1.2) :: t,t.length),a.2+r.2+3)

theorem choose_extra (v : Bool) (js : List T) (a : T → Work I) (f : T → Bill I)
    (c : ℕ) (h : ∀ j, Extra (a j) (f j) c) :
    Extra (choose v a js) (joinBill v f js) (loop js.length c) := by
  intro s
  induction js generalizing s with
  | nil => simp [choose,joinBill,loop]
  | cons j js ih =>
    obtain ⟨e,g⟩ := h j s
    obtain ⟨eq,r⟩ := ih ((f j).1 s).1
    simp only [choose,joinBill,binary,e,eq,List.length_cons,loop,Nat.succ_mul] at *
    exact ⟨trivial,by omega⟩

theorem choose_costs (v : Bool) (js : List T) {a : T → Work I} {f : T → Gen I}
    {cap size : ℕ} (le : js.length ≤ size) (h : ∀ t, Costs (a t) (f t) cap) :
    Costs (choose v a js) (many v f js) (loop size cap) := by
  intro s
  suffices H : (choose v a js s).1 = many v f js s ∧
      (choose v a js s).2 ≤ loop js.length cap from
    ⟨H.1,H.2.trans (loop_le le le_rfl)⟩
  clear le
  induction js generalizing s with
  | nil => simp [choose,many,loop]
  | cons j js ih =>
    obtain ⟨eq,lim⟩ := h j s
    obtain ⟨ok,fee⟩ := ih (f j s).1
    simp only [choose,many,binary,eq,ok,loop,List.length_cons,Nat.succ_mul] at *
    exact ⟨trivial,by omega⟩

def rowRun (a : Digits → Work I) : List Digits → Mem I → Sheet I × ℕ
  | [],s => ((s,[]),1)
  | x::xs,s =>
    let z := rowRun a xs s
    let r := a x z.1.1
    ((r.1.1,(x,r.1.2)::z.1.2),z.2+r.2+3)

theorem rowRun_eq (a : Digits → Work I) (f : Digits → Bill I) (c : ℕ)
    (h : ∀ x, Extra (a x) (f x) c) (xs : List Digits) (s : Mem I) :
    (rowRun a xs s).1 = (sheet f xs s).1 ∧
    (rowRun a xs s).2 ≤ (sheet f xs s).2 + loop xs.length c := by
  induction xs with
  | nil => simp [rowRun,sheet,loop]
  | cons x xs ih =>
    obtain ⟨eq,lim⟩ := h x (sheet f xs s).1.1
    simp only [rowRun,sheet,ih.1,eq,List.length_cons,loop,Nat.succ_mul] at *
    exact ⟨trivial,by omega⟩

def levelRun (xs : List Digits) (a : Batch I) : ℕ → Mem I → Sheet I × ℕ
  | 0,s => ((s,[]),1)
  | d+1,s =>
    let z := levelRun xs a d s
    let r := rowRun (a z.1.2) xs z.1.1
    (r.1,z.2+r.2+3)

theorem levelRun_eq (xs : List Digits) (a : Batch I) (f : TaskCode I) (c : ℕ)
    (h : ∀ l x, Extra (a l x) (f l x) c) (d : ℕ) (s : Mem I) :
    (levelRun xs a d s).1 = (Direct.Flat.rounds xs f d s).1 ∧
    (levelRun xs a d s).2 ≤ (Direct.Flat.rounds xs f d s).2 + loop d (loop xs.length c) := by
  induction d with
  | zero => simp [levelRun,Direct.Flat.rounds,loop]
  | succ d ih =>
    let z := Direct.Flat.rounds xs f d s
    obtain ⟨eq,lim⟩ := rowRun_eq _ _ _ (h z.1.2) xs z.1.1
    unfold z at eq lim
    simp only [levelRun,Direct.Flat.rounds,ih.1,eq,loop,Nat.succ_mul] at *
    exact ⟨trivial,by omega⟩

#print axioms levelRun_eq

end Hazard.Build.Costed.First
