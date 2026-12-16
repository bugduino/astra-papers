import SourcePass

/-! Lift the source walks through the two nested choices of reports
and the buffers. The additive term is the extra cost over preparing
the templates. It is independent of the current gate addresses. -/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public

variable {I C U V T : Type} {n k m b : ℕ}

def Extra (w : Work I) (f : Bill I) (c : ℕ) :=
  ∀ s, (w s).1 = f.1 s ∧ (w s).2 ≤ f.2 + c

theorem join_extra_cost (v : Bool) (js : List T) (a : T → Work I) (f : T → Bill I)
    (c : ℕ) (h : ∀ j, Extra (a j) (f j) c) :
    Extra (joinWork v a js) (joinBill v f js) (js.length*c) := by
  intro s
  induction js generalizing s with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons j js ih =>
    obtain ⟨e,g⟩ := h j s
    obtain ⟨eq,r⟩ := ih ((f j).1 s).1
    simp only [joinWork,joinBill,binary,e,eq,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

def job [DecidableEq C] (cs : List C) (p : Plan (Fin n) C U V) (src : Mem (Fin n))
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) : Work (Fin n) :=
  joinWork true (fun a => joinWork false (fun d => copyJob src
    (litBill cs p hash block l x (fun v => if v then a else d))) (reports k)) (reports k)

def extraPass (n k r : ℕ) := 2^(2*k) * (2^(2*k)*passCost n r)

theorem job_extra [DecidableEq C] (cs : List C) (p : Plan (Fin n) C U V) (src : Mem (Fin n))
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) :
    Extra (job cs p src hash block l x) (stageBill cs p src hash block l x)
      (extraPass n k src.length) := by
  have H : Extra (job cs p src hash block l x) (stageBill cs p src hash block l x)
      ((reports k).length*((reports k).length*passCost n src.length)) :=
    join_extra_cost _ _ _ _ _ fun _ => join_extra_cost _ _ _ _ _ fun _ => copy_spec _ _
  intro s
  have q := reports_size k
  exact ⟨(H s).1,(H s).2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul q (Nat.mul_le_mul_right _ q)) _)⟩

abbrev Batch (I : Type) := Slots Digits → Digits → Work I

def walkRows (a : Digits → Work I) : List Digits → Mem I → Sheet I × ℕ
  | [],s => ((s,[]),0)
  | x::xs,s =>
    let z := walkRows a xs s
    let r := a x z.1.1
    ((r.1.1,(x,r.1.2)::z.1.2),z.2+r.2)

theorem walkRows_eq (a : Digits → Work I) (f : Digits → Bill I) (c : ℕ)
    (h : ∀ x, Extra (a x) (f x) c) (xs : List Digits) (s : Mem I) :
    (walkRows a xs s).1 = (sheet f xs s).1 ∧
    (walkRows a xs s).2 ≤ (sheet f xs s).2 + xs.length*c := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨eq,lim⟩ := h x (sheet f xs s).1.1
    simp only [walkRows,sheet,ih.1,eq,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

def walkLevels (xs : List Digits) (a : Batch I) : ℕ → Mem I → Sheet I × ℕ
  | 0,s => ((s,[]),0)
  | d+1,s =>
    let z := walkLevels xs a d s
    let r := walkRows (a z.1.2) xs z.1.1
    (r.1,z.2+r.2)

theorem walkLevels_eq (xs : List Digits) (a : Batch I) (f : TaskCode I) (c : ℕ)
    (h : ∀ l x, Extra (a l x) (f l x) c) (d : ℕ) (s : Mem I) :
    (walkLevels xs a d s).1 = (rounds xs f d s).1 ∧
    (walkLevels xs a d s).2 ≤ (rounds xs f d s).2 + d*(xs.length*c) := by
  induction d with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ d ih =>
    let z := rounds xs f d s
    obtain ⟨eq,lim⟩ := walkRows_eq _ _ _ (h z.1.2) xs z.1.1
    unfold z at eq lim
    simp only [walkLevels,rounds,ih.1,eq,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

#print axioms walkLevels_eq

end Hazard.Build.Direct.Flat
