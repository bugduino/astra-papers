import ScanCompiler

/-! A single partial charge for the scan interpreter and the numbered
gate writer. The algebraic behaviour is that of the emitted file. -/
namespace Hazard.Build.Costed.Rates
open Fast Public Direct.Flat Direct Packing Emit Recolor Direct.Flat.Format

def prepared (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  let kit := concreteKit (enough n)
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  let t := runMenu (enough n)
  let sc := (Tables.scheduleFor n k hk hn).val
  let z := labor sc t.out.2 t.out.1 src []
  let d := dist z.1.1 z.1.2
  (Op.gate true d d :: z.1.1,z.2+t.cost)

theorem setup :
    ∃ c : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)),
      (prepared n k hk hn src).1 = emit n k hk hn src ∧
      (prepared n k hk hn src).2 ≤ 2^(c*k)*(n+1)^c*(src.length+1)^2 := by
  obtain ⟨c,h⟩ := (visits_small.add extras_small).add price_small
  refine ⟨c,fun n k hk hn src => ?_⟩
  have cap := h ⟨n,k,src.length,hk,hn⟩
  dsimp only [Packing.Input.base] at cap
  rw [mul_one,mul_pow,← pow_mul,mul_comm k c] at cap
  obtain ⟨eq,lim⟩ := account_eq _ (Tables.scheduleFor n k hk hn).property.2
    (concreteKit (Packing.enough n)) src
  rw [split_cost] at lim
  simp only [prepared,(run_spec (enough n) (width_pos n)).1]
  refine ⟨eq,(Nat.add_le_add lim (run_spec (enough n) (width_pos n)).2).trans ?_⟩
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

end Hazard.Build.Costed.Rates
