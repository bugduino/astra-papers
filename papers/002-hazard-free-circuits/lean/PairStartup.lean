import PairPalette

/-! Initial state and report generation from the two input numbers alone.
The same closed cell program is used for all input sizes and budgets. -/
namespace Hazard.Machine
open Cell Build Packing Public Recolor

def params : Task Packing.Input :=
  ⟨fun x => Cell.pair (num x.n) (num x.k),Packing.Input.base,base_two⟩

theorem packed {f : Packing.Input → ℕ} (h : Small f) : Fits params f := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun i => by simpa only [mul_one] using h i⟩

theorem inputN : Count params Packing.Input.n := ⟨Runs.input.fst,packed smallN⟩
theorem inputK : Count params Packing.Input.k := ⟨Runs.input.snd,packed smallK⟩

theorem radixCount : Count params (fun x => Naming.radix (Packing.width x.n + 1)) := by
  refine inputN.width.succ.radix (packed (Costed.width_exp 2)) ?_
  apply (packed (poly_width 2)).mono
  intro x
  let b := Packing.width x.n + 1
  have H := Nat.lt_two_pow_self (n:=b)
  rw [sq,pow_mul]
  exact Nat.pow_le_pow_left H _

theorem menuCount : Count params (fun x => menuSize (Packing.width x.n)) := by
  have w := inputN.width.succ
  have q := inputN.width.order
  have h (x : Packing.Input) : 0 < Fintype.card (Alphabet (Packing.width x.n)) :=
    Fintype.card_pos
  have size := packed (Costed.width_exp 37)
  have both : Fits params (fun x => menuSize (Packing.width x.n)) :=
    size.mono fun _ => menuSize_le _
  have P := q.pow radixCount h (both.mono fun i =>
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have D := (Count.const 3).pow ((Count.const 2).times w) (fun _ => by decide)
    (both.mono fun i => by
      unfold menuSize
      dsimp only
      exact ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (h i))))
  exact P.times (((Count.const 3).times q).succ.times D).succ

def startKeys (n k : ℕ) :=
  let p := concreteKit (enough n)
  letI := p.field
  letI := p.eqD
  letI := p.eqK
  letI := p.eqJ
  letI := p.sizeD
  Direct.Flat.codes (indices p.data) (menu p.data).start (blockLimit k (Packing.width n)) k

def initial (n k : ℕ) := Cell.pair (series record (Build.reports k)) (series digits (startKeys n k))

theorem startup : Runs params (fun x => initial x.n x.k) := by
  have H := Runs.reports inputK ((packed (twoK.power 2)).mono fun x => by
    rw [← pow_mul,mul_comm 2])
  refine H.both ?_
  let kit (x : Packing.Input) := concreteKit (enough x.n)
  let C (x : Packing.Input) := ((kit x).D → (kit x).K) × (kit x).J
  letI instK (x : Packing.Input) := (kit x).field
  letI instD (x : Packing.Input) := (kit x).eqD
  letI instK' (x : Packing.Input) := (kit x).eqK
  letI instJ (x : Packing.Input) := (kit x).eqJ
  letI instS (x : Packing.Input) := (kit x).sizeD
  let cs (x : Packing.Input) : List (C x) := indices (kit x).data
  let z (x : Packing.Input) : C x := (menu (kit x).data).start
  have e (x : Packing.Input) : (cs x).length = menuSize (Packing.width x.n) := names_length _
  have m := inputK.blocks inputN.width (fun _ => Nat.succ_pos _)
  have l := menuCount.cast (fun i => (e i).symm)
  have F : Runs params (fun x => palette (cs x)) :=
    (Runs.range l).cast fun i => named _ (names_nodup _)
  have pos (x : Packing.Input) : 0 < (cs x).length := by
    rw [e]
    unfold menuSize
    exact Nat.mul_pos (Nat.pow_pos Fintype.card_pos) (Nat.succ_pos _)
  exact Runs.keys z inputK m F l.bound pos ((packed state_size).mono fun i =>
    Nat.pow_le_pow_left ((e i).le.trans (menuSize_le _)) _)

theorem initial_program : ∃ (p : Code) (c : ℕ), ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    let r := run p (Cell.pair (num n) (num k))
    r.1 = initial n k ∧ r.2 ≤ 2^(c*k)*(n+1)^c := by
  obtain ⟨p,h,c,q⟩ := startup
  refine ⟨p,c,fun n k hk hn => ?_⟩
  let i : Packing.Input := ⟨n,k,0,hk,hn⟩
  refine ⟨h i, (q i).trans ?_⟩
  change (2^k*(n+1))^c ≤ _
  rw [mul_pow,← pow_mul,mul_comm k]

#print axioms initial_program

end Hazard.Machine
