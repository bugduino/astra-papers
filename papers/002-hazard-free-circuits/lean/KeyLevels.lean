import KeyMeter

/-! Charges for all state lookups across successive rows, including
the empty row and the final root lookup. -/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public Packing
variable {I C U V : Type} {n k b m : ℕ}

abbrev Sheet (I : Type) := Mem I × Slots Digits
abbrev TaskCode (I : Type) := Slots Digits → Digits → Bill I

def sheet (f : Digits → Bill I) : List Digits → Mem I → Sheet I × ℕ
  | [],s => ((s,[]),0)
  | x::xs,s =>
    let z := sheet f xs s
    let a := f x
    let r := a.1 z.1.1
    ((r.1,(x,r.2)::z.1.2),z.2+a.2)

theorem sheet_eq (f : Digits → Bill I) (keys : List Digits) (s : Mem I) :
    (sheet f keys s).1 = row (fun x => (f x).1) keys s ∧
    (sheet f keys s).1.2.length = keys.length := by
  induction keys with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [sheet,row,← ih.1]
    exact ⟨rfl,congrArg Nat.succ ih.2⟩

theorem sheet_le (f : Digits → Bill I) (keys : List Digits) (s : Mem I) (c : ℕ)
    (h : ∀ x ∈ keys, (f x).2 ≤ c) : (sheet f keys s).2 ≤ keys.length*c := by
  induction keys with
  | nil => simp [sheet]
  | cons x xs ih =>
    rw [sheet,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))) (h x (by simp))

def rounds (keys : List Digits) (f : TaskCode I) : ℕ → Mem I → Sheet I × ℕ
  | 0,s => ((s,[]),0)
  | d+1,s =>
    let z := rounds keys f d s
    let r := sheet (f z.1.2) keys z.1.1
    (r.1,z.2+r.2)

theorem rounds_eq (keys : List Digits) (f : TaskCode I) (d : ℕ) (s : Mem I) :
    (rounds keys f d s).1 = run keys (fun l x => (f l x).1) d s ∧
    (rounds keys f d s).1.2.length ≤ keys.length := by
  induction d with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ d ih =>
    rw [rounds,run,← ih.1]
    exact ⟨(sheet_eq _ _ _).1,(sheet_eq _ _ _).2.le⟩

theorem rounds_le (keys : List Digits) (f : TaskCode I) (d : ℕ) (s : Mem I)
    (c : ℕ) (h : ∀ l : Slots Digits, l.length ≤ keys.length →
      ∀ x ∈ keys, (f l x).2 ≤ c) :
    (rounds keys f d s).2 ≤ d*(keys.length*c) := by
  induction d with
  | zero => simp [rounds]
  | succ d ih =>
    rw [rounds,Nat.succ_mul]
    exact Nat.add_le_add ih (sheet_le _ _ _ _ (h _ (rounds_eq keys f d s).2))

abbrev Work (I : Type) := Mem I → (Mem I × ℕ) × ℕ
variable [DecidableEq C]

def sectionJob (cs : List C) (p : Plan (Fin n) C U V) (src : Mem (Fin n))
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m) : Work (Fin n) := fun s =>
  let keys := codes cs p.start m k
  let z := rounds keys (stageBill cs p src hash block) (2*k+1) s
  let r := getBill z.1.2 (freshKey (cs.idxOf p.start) m k)
  (r.1 z.1.1,z.2+r.2)

def sectionTime (n k b l c : ℕ) := (2*k+1)*(l*stageTime n k b c)+c
def palette (b : ℕ) := 2^(37*(b+1))
def rows (m k b : ℕ) := palette b ^ m * (k+1)^2
def query (m k b : ℕ) := scanTime (rows m k b) (m+2) (k+palette b)
def limit (n k b m : ℕ) := sectionTime n k b (rows m k b) (query m k b)

theorem section_spec (cs : List C) (full : ∀ c, c ∈ cs) (p : Plan (Fin n) C U V)
    (sm : p.Small b) (hc : cs.length ≤ palette b) (src : Mem (Fin n))
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m) (s : Mem (Fin n)) :
    let r := sectionJob cs p src hash block s
    r.1 = sectionCode p src (List.finRange n) (reports k) (states cs p.start m k) hash block s ∧
    r.2 ≤ limit n k b m := by
  let ls := codes cs p.start m k
  let f := stageBill cs p src hash block
  let z := rounds ls f (2*k+1) s
  have H := rounds_eq ls f (2*k+1) s
  have len : ls.length ≤ rows m k b := by
    simp only [ls,codes,List.length_map]
    simpa only [rows,palette,Fintype.card_fin] using states_size p.start m k hc
  have cap (l : Slots Digits) (hl : l.length ≤ ls.length) :
      scanTime l.length (m+2) (k+cs.length) ≤ query m k b := by
    unfold query scanTime
    have := hl.trans len
    gcongr
  constructor
  · rw [← local_eq cs full]
    have eq := H.1
    simp only [f,stage_gen] at eq
    change access z.1.2 (freshKey _ _ _) z.1.1 = _
    dsimp only [localCode]
    rw [show z.1 = _ from eq]; rfl
  · have charges : z.2 ≤ (2*k+1)*(ls.length*stageTime n k b (query m k b)) := by
      apply rounds_le
      intro l hl x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact stage_cap cs full p sm src hash block l y _ (cap l hl)
    have root : (scan (freshKey (cs.idxOf p.start) m k) z.1.2).2 ≤ query m k b := by
      rw [fresh_eq]
      exact (scan_key cs full _ _).trans (cap _ H.2)
    exact Nat.add_le_add (charges.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ len))) root

#print axioms section_spec

end Hazard.Build.Direct.Flat
