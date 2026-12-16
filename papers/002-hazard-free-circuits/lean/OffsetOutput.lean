import OffsetFlow

/-! The address writer produces the same file. Its additional charge
counts construction of each list cell and every address walk. -/
namespace Hazard.Build.Costed.Alloc
open Direct Direct.Flat Direct.Flat.Format Emit Public Fast BinaryField.Scan
variable {I : Type}

def lastGate (f : Writer I ℕ) := thenDo f fun x => link true x x

theorem last_ok {f : Writer I ℕ} {g : Gen I} (h : Spec f g) :
    ((lastGate f) []).out.1 = finish g ∧
    ((lastGate f) []).cost ≤ 10*(finish g).length^2 := by
  obtain ⟨eq,hc⟩ := h.seq (fun x => link_ok true x x) []
  exact ⟨congrArg Prod.fst eq,(Nat.le_add_right _ _).trans hc⟩

def issue {n k b : ℕ} (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :=
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  lastGate (complete sc (menu kit.data) (indices kit.data) src) []

theorem issue_ok {n k b : ℕ} (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :
    (issue sc kit src).out.1 = renderRows sc kit src ∧
    (issue sc kit src).cost ≤ 10*(renderRows sc kit src).length^2 := by
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  exact last_ok (complete_ok sc (menu kit.data) (indices kit.data) src)

def gateRows (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  issue (Tables.scheduleFor n k hk hn).val (concreteKit (Packing.enough n)) src

theorem gateRows_ok (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :
    (gateRows n k hk hn src).out.1 = emit n k hk hn src ∧
    (gateRows n k hk hn src).cost ≤ 10*(emit n k hk hn src).length^2 := by
  rw [← Direct.Flat.emit_eq]
  exact issue_ok ..

def totalExponent (c d : ℕ) := c + (10 + ((d+1)+(d+1))) + 1

theorem combine_cost (n k s l a u c d : ℕ) (hk : 1 ≤ k)
    (len : l ≤ 2^(d*k)*(n+1)^d*(s+1))
    (h : a ≤ 2^(c*k)*(n+s+1)^c) (w : u ≤ 10*l^2) :
    a + u ≤ 2^(totalExponent c d*k)*(n+s+1)^totalExponent c d := by
  let b := scale n k s
  have two : 2 ≤ b := by
    exact (show 2 ≤ 2^k from (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hk)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have A : Under b a c := by
    unfold Under
    dsimp only [b,scale]
    rwa [mul_pow,← pow_mul,mul_comm k]
  have L := scale_bound d n k s 1 l (by simpa using len)
  rw [sq] at w
  have Z : Under b (a+u) (totalExponent c d) :=
    A.plus (((Format.literal two 10).prod (L.prod L)).sub w) two
  unfold Under at Z
  dsimp only [b,scale] at Z
  rwa [mul_pow,← pow_mul,mul_comm k] at Z

def encoded (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) : File :=
  let v := gateRows n k hk hn src
  let w := bits n v.out.1.length
  let z := writeAll w v.out.1
  ⟨w,z.1,(First.prepared n k hk hn src).2+z.2+v.cost⟩

theorem encoded_eq (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :
    encoded n k hk hn src = {First.encoded n k hk hn src with
      charge := (First.encoded n k hk hn src).charge + (gateRows n k hk hn src).cost} := by
  obtain ⟨_,h⟩ := First.setup
  simp only [encoded,First.encoded,(gateRows_ok n k hk hn src).1,(h n k hk hn src).1]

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
  obtain ⟨c,d,h⟩ := First.encoding_correct
  refine ⟨totalExponent c d,d,fun n k hk hn src hs ne => ?_⟩
  obtain ⟨e,v,l,w,z,t,m,r⟩ := h n k hk hn src hs ne
  simp only [encoded_eq]
  exact ⟨e,v,l,w,z,combine_cost n k src.length _ _ _ c d hk l t
    (gateRows_ok n k hk hn src).2,m,r⟩

#print axioms encoding_correct

end Hazard.Build.Costed.Alloc
