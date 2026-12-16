import Schedule

/-!
Executable construction of the block resolver. Its field, palette,
index names and evaluation points depend only on the block width and
input count. The initial hash and partition schedule is a separate input.
-/
namespace Hazard.Build
open Public Fast Recolor Finset Emit
variable {n k b : ℕ}

structure Kit (n b : ℕ) where
  K : Type
  J : Type
  D : Type
  field : Field K
  eqK : DecidableEq K
  eqJ : DecidableEq J
  eqD : DecidableEq D
  sizeK : Fintype K
  sizeD : Fintype D
  sizeJ : Fintype J
  data : Data (Fin n) K J D b
  good : @Adequate b (Fin n) K J D field sizeK sizeD sizeJ data

def produce (s : Schedule n k b) (kit : Kit n b) (src : List (Op (Fin n))) :=
  @generate n k b kit.K kit.J kit.D kit.field kit.eqK kit.eqD kit.sizeD kit.eqJ s kit.data src


open Naming in
def kitFromList (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (xs : List K) (nd : xs.Nodup) (fill : ∀ i, i ∈ xs)
    (sz : n ≤ 2^(2^(b+1))) (lo : 16*(b+1)^5 < Fintype.card K)
    (hi : Fintype.card K ≤ 32*(b+1)^5) : Kit n b := by
  have hb : 1 ≤ b+1 := Nat.succ_pos _
  let r := radix (b+1)
  have rb : r ≤ b+1 := (radix_spec hb).1
  have low : 2^(b+1) ≤ (b+1+1)^r := (radix_spec hb).2.1
  have high : (b+1+1)^r ≤ 2^(2*(b+1)) := (radix_spec hb).2.2
  have room : 2*(b+1) ≤ xs.length := by
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (b+1)
    have he : xs.toFinset = univ := by ext; simp [fill]
    have hu := List.toFinset_card_of_nodup nd
    rw [he,card_univ] at hu
    omega
  let nodes := points xs nd room
  let v := symbols low
  let terms := fun s => word r (v s)
  have length (s) : (terms s).length ≤ (b+1)^2 :=
    (word_len _ _).trans (by rw [sq]; exact Nat.mul_le_mul_right _ rb)
  have inj : Function.Injective (fun i => exponents (terms i)) :=
    (word_injective (b+1) r).comp v.injective
  let bits := digits n (2^(b+1))
  let name := fun i : Fin n => assign low i
  have short (i) : ∀ t ∈ name i, t.length ≤ (b+1)^2 := by
    dsimp only [name]
    rw [assign_eq]
    exact encoded_length terms length (bits i)
  have injName : Function.Injective (fun i => formalName K (name i)) := by
    have he : name = fun i => encode terms (bits i) := funext (assign_eq low)
    rw [he]
    exact distinct_names terms inj bits (different sz)
  have diff := witnesses lo name short injName
  let fs := Greedy.maps (b+1) xs
  let start : Fin fs.length := ⟨0,by unfold fs Greedy.maps; simp⟩
  let d : Data (Fin n) K (Fin fs.length) (Fin r) b :=
    ⟨name,fs.get,start,nodes,xs,List.finRange _,List.finRange _⟩
  have ok : Adequate d := by
    refine ⟨lo,hi,by simpa using rb,?_,?_,short,diff,Greedy.covers (b+1) xs fill,
      fun _ => rfl,fill,List.mem_finRange,List.mem_finRange,nd,
      List.nodup_finRange _,List.nodup_finRange _⟩
    · simpa only [Fintype.card_fin] using point_bound hb hi high
    · rw [Fintype.card_fin]
      exact (Greedy.maps_len (b+1) xs).le.trans (maps_bound hb hi)
  exact ⟨K,Fin fs.length,Fin r,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,d,ok⟩

open BinaryField in
abbrev Alphabet (b : ℕ) := Elem (Elem.modulus (16*(b+1)^5))

open BinaryField in
def concreteKit (sz : n ≤ 2^(2^b)) : Kit n b := by
  have h := Elem.dimension (16*(b+1)^5) (by positivity)
  have small : Fintype.card (Alphabet b) ≤ 32*(b+1)^5 :=
    h.2.trans (by ring_nf; exact le_rfl)
  have sz' := sz.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ b)))
  exact kitFromList (Alphabet b) (Elem.entries _) (List.nodup_dedup _) Elem.mem_entries sz' h.1 small

theorem kit_exists (sz : n ≤ 2^(2^b)) : Nonempty (Kit n b) := ⟨concreteKit sz⟩

#print axioms concreteKit

theorem produce_safe {s : Schedule n k b} (valid : s.Valid) (kit : Kit n b)
    (src : List (Op (Fin n))) :
    Safe k (source src).eval (produce s kit src).net :=
  @generate_safe n k b kit.K kit.J kit.D kit.field kit.eqK kit.eqD kit.sizeK kit.sizeD
    kit.sizeJ kit.eqJ s kit.data valid kit.good src

/-- All source sizes use the very same public tables. The returned DAG
and the actual synthesis allocation count have a common bound. -/
theorem generated_bound :
    ∃ d : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n),
      let s := (Tables.scheduleFor n k hk hn).val
      let kit := concreteKit (Packing.enough n)
      ∀ src : List (Op (Fin n)),
        let out := produce s kit src
        let budget := 2^(d*k)*(n+1)^d*(src.length+1)
        Safe k (source src).eval out.net ∧ out.cost ≤ budget ∧ out.net.size ≤ budget := by
  obtain ⟨d,h⟩ := uniform_cost
  refine ⟨d,fun n k hk hn => ?_⟩
  let s := (Tables.scheduleFor n k hk hn).val
  have valid := (Tables.scheduleFor n k hk hn).property.1
  have small := (Tables.scheduleFor n k hk hn).property.2
  let kit := concreteKit (Packing.enough n)
  refine fun src => ⟨produce_safe valid kit src,?_⟩
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  exact h n k hk hn _ _ _ s (menu kit.data) (indices kit.data) src small
    (menu_small kit.good) (index_bound kit.good) (indices_all kit.good)

#print axioms kit_exists
#print axioms produce_safe
#print axioms generated_bound

end Hazard.Build
