import InitialSweep

/-! Eager construction of the global and local hash families.
Each composition is evaluated on all input positions. -/
namespace Hazard.Build.Costed.First
open Fast Public Tables BinaryField BinaryField.Scan Resolver Packing
variable {n L w u k l : ℕ}

def make (n L w : ℕ) (wp : 0 < w) :=
  let v := initialRows n w L
  let z := Seeds.generate w w (bins w) wp
  let a := pairUp v.out z.out (fun f g =>
    freeze (List.finRange n) (⟨0,wp⟩ : Fin w) (g ∘ f))
  Job.mk a.out (a.cost+v.cost+z.cost)

def hashTime (n k l : ℕ) :=
  let u := scale n k l
  pairTime u u (loop u 2)+(sweepTime u+maxRow u+Listing.time u)+Seeds.fullTime k

theorem square_cost (wp : 0 < w) (hm : u ≤ 36*w^2) (wk : w ≤ k) :
    (Seeds.generate w w u wp).cost ≤ Seeds.fullTime k := by
  have H := (Seeds.generate_ok w w u k wp le_rfl wk hm).2
  have D := level w w u k wp le_rfl wk hm
  have L : 2*w-1 ≤ 2*k := by omega
  exact H.trans (Nat.add_le_add (D.trans (Nat.mul_le_mul_right _ L)) (Nat.mul_le_mul_right _ L))

theorem size_initial (wk : w ≤ k) (ll : L ≤ l) :
    (2*(w^2*L))^2*(4*w^2) ≤ scale n k l := by
  have D : (2*(w^2*L))^2*(4*w^2) ≤ (2*(k^2*l))^2*(4*k^2) := by gcongr
  exact D.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

private theorem sameValue {T : Type} {p q : T → Prop} (e : p = q)
    (h : Subtype p = Subtype q) (z : Subtype p) : (cast h z).val = z.val := by
  subst q
  rfl

theorem make_ok (lp : 0 < L) (wp : 0 < w) (bits : n ≤ 2^L)
    (wk : w ≤ k) (ll : L ≤ l) :
    (make n L w wp).out = (Tables.family n w L lp wp bits).val ∧
    (make n L w wp).cost ≤ hashTime n k l := by
  let m := Elem.modulus (w^2*L)
  have size := Elem.dimension (w^2*L) (Nat.mul_pos (Nat.pow_pos wp) lp)
  let F := Tables.initial L w n lp wp bits (Elem m) (Elem.entries m) (List.nodup_dedup _)
    Elem.mem_entries size.1 size.2
  have room : bins w ≤ 36*w^2 := (range_bins wp).2.le.trans (Nat.mul_le_mul_right _ (by decide))
  let G := square w (bins w) wp room
  have e : (initialRows n w L).out = F.val := (initial_ok lp wp bits wk ll).1
  have f : (Seeds.generate w w (bins w) wp).out = G.val := (Seeds.measured_square wp room).1
  have hl : F.val.length ≤ scale n k l := F.property.1.trans (size_initial wk ll)
  have hr : G.val.length ≤ scale n k l := by
    have H := tree_len w w (bins w) wp le_rfl room
    rw [tree_eq w w (bins w) wp le_rfl room] at H
    exact H.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left 32 wk)).trans (Nat.le_add_left _ _))
  have hn : n ≤ scale n k l := by
    dsimp only [scale]
    repeat' first | exact Nat.le_refl _ | apply le_trans _ (Nat.le_add_right _ _)
  simp only [make,e,f,pair_eq,freeze_eq _ List.mem_finRange]
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add ?_ (initial_ok lp wp bits wk ll).2)
    (square_cost wp room wk)⟩
  · unfold Tables.family
    simp only [eq_mpr_eq_cast]
    rw [sameValue (by simp only [pow_mul])]
    rfl
  exact (pair_le _ _ _ _ (fun _ _ _ _ => frozen _ _ _ (List.length_finRange.le.trans hn))).trans
    (pair_mono hl hr le_rfl)

def lengthCap (n b : ℕ) := 2*n+2^b
def tariff (n k b : ℕ) := hashTime n k (lengthCap n b)

theorem scale_small : Small (fun x => scale x.n x.k (lengthCap x.n (Packing.width x.n))) := by
  have two := number 2
  have four := number 4
  have pow : Small (fun x => 2^(32*x.k)) := by
    refine dominated (twoK.power 32) fun x => ?_
    rw [← pow_mul,mul_comm 32]
  have z : Small (fun x => 2^Packing.width x.n) :=
    dominated (width_exp 1) (fun _ => Nat.pow_le_pow_right (by decide)
      (by rw [one_mul]; exact Nat.le_succ _))
  have s := (two.times smallN).add z
  have d := (smallK.power 2).times s
  have t := four.times (smallK.power 2)
  exact (((((smallN.add s).add (four.times d)).add t).add ((two.times d).times t)).add
    (((two.times d).power 2).times t)).add pow

theorem tariff_small : Small (fun x => tariff x.n x.k (Packing.width x.n)) := by
  have a := scale_small
  have b := number 2
  have row := (((budget_small a a).add a).add b).add (loop_small (a.add (number 1)) (a.add b))
  have pair := (loop_small (a.times a) (loop_small a b)).add (loop_small a (loop_small a (number 3)))
  exact (pair.add (((sweep_small a).add row).add (Listing.time_small a))).add Seeds.full_small

def globalRows (n k : ℕ) (hk : 1 ≤ k) := make n (depth (2*n) + 1) k hk

theorem global_ok (hk : 1 ≤ k) (hn : k ≤ n) (b : ℕ) :
    (globalRows n k hk).out = (hashes n k hk hn).val ∧
    (globalRows n k hk).cost ≤ tariff n k b := by
  have H := interval (m:=2*n) (by omega)
  have size : depth (2*n)+1 ≤ lengthCap n b := by
    have := Nat.lt_two_pow_self (n:=depth (2*n))
    exact (show depth (2*n)+1 ≤ 2*n by omega).trans (Nat.le_add_right _ _)
  exact make_ok (Nat.succ_pos _) hk (le_trans (by omega : n ≤ 2*n) H.2) le_rfl size

#print axioms global_ok

end Hazard.Build.Costed.First
