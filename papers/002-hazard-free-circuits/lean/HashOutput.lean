import StateWorking

/-! Indexed gate files with the global and local hash generation
included. The charge does not include every operation of gate assembly. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor Direct.Flat.Format Rates Reads ScheduleRows
variable {n k : ℕ}

theorem ready_work (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :
    let sz := enough n
    let sc := (Tables.scheduleFor n k hk hn).val
    let kit := concreteKit sz
    letI := kit.field
    letI := kit.eqK
    letI := kit.eqD
    letI := kit.eqJ
    letI := kit.sizeD
    let z := ready (nameTest (Keys.kitTests sz) ⟨0,hk.trans hn⟩) (readMenu sz) sc (partitions (width_pos n) sz) (menu kit.data) (indices kit.data) src []
    let d := dist z.1.1 z.1.2
    (Op.gate true d d :: z.1.1) = emit n k hk hn src ∧
    z.2 ≤ chargeAll n k (Packing.width n) src.length + scheduleTime n k (Packing.width n) := by
  let sz := enough n
  let sc := (Tables.scheduleFor n k hk hn).val
  let kit := concreteKit sz
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  obtain ⟨eq,le⟩ := ready_ok (read_ok sz (width_pos n)) (menu_small kit.good)
    (nameTest (Keys.kitTests sz) ⟨0,hk.trans hn⟩) _ (index_bound kit.good)
    (indices_all kit.good) src sc (Tables.scheduleFor n k hk hn).property.2
    (partitions (width_pos n) sz) (partitions_ok hk hn (width_pos n) sz) []
  exact ⟨congrArg (fun z : Mem (Fin n) × ℕ =>
    Op.gate true (dist z.1 z.2) (dist z.1 z.2) :: z.1) eq,le⟩

def prepared (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  let kit := concreteKit (enough n)
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  let t := runMenu (enough n)
  let u := start n k hk (width_pos n)
  let y := workWith (nameTest (Keys.kitTests (enough n)) ⟨0,hk.trans hn⟩)
    (readMenu (enough n)) u.out.1 u.out.2 t.out.2 t.out.1 src
  let z := y.out
  let d := dist z.1.1 z.1.2
  (Op.gate true d d :: z.1.1,z.2+(t.cost+u.cost+y.cost))

theorem setup :
    ∃ c : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)),
      (prepared n k hk hn src).1 = emit n k hk hn src ∧
      (prepared n k hk hn src).2 ≤ 2^(c*k)*(n+1)^c*(src.length+1)^2 := by
  obtain ⟨c,h⟩ := (visits_small.add (digit_small.add schedule_small)).add ((price_small.add start_small).add lists_small)
  refine ⟨c,fun n k hk hn src => ?_⟩
  have cap := h ⟨n,k,src.length,hk,hn⟩
  dsimp only [Packing.Input.base] at cap
  rw [mul_one,mul_pow,← pow_mul,mul_comm k c] at cap
  obtain ⟨eq,lim⟩ := ready_work n k hk hn src
  rw [split_digits,add_assoc] at lim
  have H := start_ok hk hn (width_pos n) (enough n)
  let sz := enough n
  let kit := concreteKit sz
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  letI := kit.sizeK
  letI := kit.sizeJ
  have E := workWith_ok (nameTest (Keys.kitTests sz) ⟨0,hk.trans hn⟩)
    (readMenu sz) (Tables.automatic n k (Packing.width n) hk hn (width_pos n) (enough n)).val (partitions (width_pos n) sz)
    (menu kit.data) (indices kit.data) src (index_bound kit.good)
  simp only [prepared,(run_spec (enough n) (width_pos n)).1,H.1]
  rw [E.1]
  refine ⟨eq,(Nat.add_le_add lim (Nat.add_le_add (Nat.add_le_add (run_spec (enough n) (width_pos n)).2 H.2) E.2)).trans ?_⟩
  exact (Costed.absorb n k (Packing.width n) src.length _ _).trans (Nat.mul_le_mul_right _ cap)

def encoded (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) : File :=
  let v := prepared n k hk hn src
  let w := bits n v.1.length
  let z := writeAll w v.1
  ⟨w,z.1,v.2+z.2⟩

theorem encoding_correct :
    ∃ c d : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)),
      valid src → src ≠ [] →
      let f := encoded n k hk hn src
      let code := emit n k hk hn src
      unpack n f.width f.data = some code ∧ valid code ∧
      code.length ≤ 2^(d*k)*(n+1)^d*(src.length+1) ∧
      f.width ≤ maxBits d n k src.length ∧
      f.data.length = code.length*(2*f.width+3) ∧
      f.charge ≤ 2^(c*k)*(n+src.length+1)^c ∧
      (∀ x : Fin n → Bool, signal code (fun i => some (x i)) = signal src (fun i => some (x i))) ∧
      ∀ w : Word (Fin n), (stars w).card ≤ k → ∀ v : Bool,
        signal code w = some v ↔ ∀ x, Ext w x → signal src (fun i => some (x i)) = some v := by
  obtain ⟨d,h⟩ := direct
  obtain ⟨c,hc⟩ := setup
  refine ⟨power c d,d,fun n k hk hn src hs ne => ?_⟩
  let code := emit n k hk hn src
  obtain ⟨hv,hl,hb,hw⟩ := h n k hk hn src hs ne
  obtain ⟨eq,lim⟩ := hc n k hk hn src
  obtain ⟨len,fee⟩ := written (bits n code.length) _ code hv le_rfl
  simp only [encoded,eq]
  exact ⟨round_trip _ _ hv (room _ _),hv,hl,width_le _ _ _ _ _ hl,len,
    combined c d n k _ _ _ _ hk hl lim fee,hb,hw⟩


#print axioms encoding_correct

end Hazard.Build.Costed.First
