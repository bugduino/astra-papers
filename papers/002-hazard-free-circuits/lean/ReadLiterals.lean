import MenuCalls

/-! The signed literal bank uses the actual lookup jobs. Reuse the
first colour for the hash bit and both coordinates of the filter key. -/
namespace Hazard.Build.Costed.Reads
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan
variable {n k b m d : ℕ} {C U V : Type} [DecidableEq C]

def literal (r : Reader (Fin n) C U V) (cs : List C) (p : Plan (Fin n) C U V)
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) (t : Pair k) (i : Fin n) (a : Bool) : Bill (Fin n) :=
  let z := decode cs p.start m k x
  let c := shades r block z.1
  let g := c i
  if g.out = .U then
    let s := !a
    let work := if 0 < remaining z.2 s then
        resolve r p (z.1 (block i)) i (paint s)
          (fun new => getBill l (Direct.Flat.update x (block i).val (cs.idxOf new) s))
      else (constant (!s),0)
    (binary s work.1 (input i a),work.2+g.cost+3)
  else
    let bit := decide (g.out = .A)
    let j := (bit,hash bit i)
    let v := others (List.finRange n) hash j c i
    (binary j.1 (Direct.parity v.out (twist (t (!j.1) j) a)) (input i a),g.cost+v.cost+3)

theorem literal_ok {r : Reader (Fin n) C U V} {p : Plan (Fin n) C U V}
    (h : Correct r p (probeTime n b)) (sm : p.Small b) (pos : 1 ≤ probeTime n b) (cs : List C)
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) (t : Pair k) (i : Fin n) (a : Bool) :
    Surcharge (literal r cs p hash block l x t i a) (litBill cs p hash block l x t i a)
      (asks p block (decode cs p.start m k x) i a * probeTime n b + perTree n b) := by
  have fee := treeFee_le (d:=probeTime n b) sm.1 sm.2
  unfold perTree
  let z := decode cs p.start m k x
  have E (u : Fin n) : (shades r block z.1 u).out = combine block p.color z.1 u :=
    (h.color _ _).1
  have L : (shades r block z.1 i).cost ≤ probeTime n b := (h.color _ _).2
  simp only [literal,litBill,asks,← show z = decode cs p.start m k x from rfl,E]
  by_cases hu : combine block p.color z.1 i = .U
  · rw [if_pos hu,if_pos hu,if_pos hu]
    by_cases q : 0 < remaining z.2 (!a)
    · rw [if_pos q,if_pos q,if_pos q,add_mul,one_mul]
      have H := resolve_ok h (z.1 (block i)) i (paint (!a))
        (fun new => getBill l (Direct.Flat.update x (block i).val (cs.idxOf new) (!a)))
      simp only [Surcharge,H.1]
      exact ⟨trivial,by have := H.2;omega⟩
    · simp [q,Surcharge]
      omega
  · have H := others_ok h (List.finRange n) block z.1 hash i pos
    rw [if_neg hu,if_neg hu,if_neg hu]
    dsimp only [key] at H
    simp only [Surcharge,key,H.1,add_mul]
    exact ⟨trivial,by have := H.2;omega⟩

theorem signed_sum {f g : Fin n → Bool → Bill (Fin n)} (d : Fin n → Bool → ℕ)
    (h : ∀ i a, Surcharge (f i a) (g i a) (d i a)) (src : Mem (Fin n)) :
    Surcharge (prepareCopy src f) (prepareCopy src g)
      (prepareCopy [] (fun i a => (constant false,d i a))).2 := by
  constructor
  · rw [copy_gen,copy_gen]
    simp only [fun i a => (h i a).1]
  · simp only [prepareCopy,bank,Function.comp_apply,List.map_ofFn,Fin.sum_ofFn,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have A := (h i false).2
    have B := (h i true).2
    omega

def stage (r : Reader (Fin n) C U V) (cs : List C) (p : Plan (Fin n) C U V)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) : Work (Fin n) :=
  joinWork true (fun a => joinWork false (fun d => copyJob src
    (literal r cs p hash block l x (fun v => if v then a else d))) (reports k)) (reports k)

theorem stage_extra {r : Reader (Fin n) C U V} {p : Plan (Fin n) C U V}
    (h : Correct r p (probeTime n b)) (sm : p.Small b) (cs : List C)
    (src : Mem (Fin n)) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) :
    Extra (stage r cs p src hash block l x) (stageBill cs p src hash block l x)
      (extraPass n k src.length + bankPass n k b) := by
  let z := decode cs p.start m k x
  have pos : 1 ≤ probeTime n b := by unfold probeTime loop;omega
  have H (t : Pair k) : Extra (copyJob src (literal r cs p hash block l x t))
      (prepareCopy src (litBill cs p hash block l x t))
      (passCost n src.length + reads p block z b) := by
    intro s
    obtain ⟨eq,hc⟩ := copy_spec src (literal r cs p hash block l x t) s
    have B : Surcharge (prepareCopy src (literal r cs p hash block l x t))
        (prepareCopy src (litBill cs p hash block l x t)) (reads p block z b) :=
      signed_sum _ (literal_ok h sm pos cs hash block l x t) _
    rw [eq,B.1]
    exact ⟨rfl,by have := B.2;omega⟩
  have L : Extra (stage r cs p src hash block l x) (stageBill cs p src hash block l x)
      ((reports k).length*((reports k).length*(passCost n src.length + reads p block z b))) :=
    join_extra_cost _ _ _ _ _ fun _ => join_extra_cost _ _ _ _ _ fun _ => H _
  intro s
  refine ⟨(L s).1,(L s).2.trans ?_⟩
  unfold extraPass bankPass
  rw [← mul_add,← mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul (reports_size k)
    (Nat.mul_le_mul (reports_size k) (Nat.add_le_add_left (reads_le p sm block z) _))) _

end Hazard.Build.Costed.Reads
