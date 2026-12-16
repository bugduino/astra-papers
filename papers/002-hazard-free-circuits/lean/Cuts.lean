import FirstHash
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
Order cuts and composition of families in the perfect hash lemma.
A split enumerates all thresholds in the common input interval, one
map from each subproblem, and uses disjoint output intervals.
-/
namespace Hazard.Hash
noncomputable section
open Classical Finset

variable {P : Type} {m k l w : ℕ}

def perfect (w : ℕ) {n : ℕ} (H : Finset (P → Fin n)) : Prop :=
  ∀ S : Finset P, S.card ≤ w → ∃ h ∈ H, Set.InjOn h (S : Set P)

theorem split_at (S : Finset (Fin m)) (count : S.card = k+l) (right : 0 < l) :
    ∃ t : Fin m, (S.filter (· < t)).card = k ∧ (S.filter (fun i => ¬i < t)).card = l := by
  let j : Fin (k+l) := ⟨k,by omega⟩
  let e := S.orderEmbOfFin count
  have eq : S.filter (· < e j) = (Iio j).image e := by
    have him : univ.image e = S := by
      ext x
      rw [mem_image]
      simp only [mem_univ,true_and]
      change x ∈ Set.range (S.orderEmbOfFin count) ↔ x ∈ S
      rw [range_orderEmbOfFin]
      rfl
    calc
      _ = (univ.image e).filter (· < e j) := by rw [him]
      _ = _ := by
        rw [filter_image]
        congr 1
        ext i
        simp
  have left : (S.filter (· < e j)).card = k := by
    rw [eq,card_image_of_injective _ e.injective,Fin.card_Iio]
  refine ⟨e j,left,?_⟩
  have both := filter_card_add_filter_neg_card_eq_card (s := S) (fun i => i < e j)
  omega

def splice (t : Fin m) (f : Fin m → Fin k) (g : Fin m → Fin l)
    (i : Fin m) : Fin (k+l) :=
  finSumFinEquiv (if i < t then Sum.inl (f i) else Sum.inr (g i))

theorem splice_inj (S : Finset (Fin m)) (t : Fin m) (f : Fin m → Fin k) (g : Fin m → Fin l)
    (left : Set.InjOn f (↑(S.filter (· < t)) : Set _))
    (right : Set.InjOn g (↑(S.filter (fun i => ¬i < t)) : Set _)) :
    Set.InjOn (splice t f g) (S : Set _) := by
  intro i hi j hj h
  have hh := finSumFinEquiv.injective h
  by_cases a : i < t <;> by_cases b : j < t <;> simp only [a,b,if_true,if_false] at hh
  · exact left (mem_filter.mpr ⟨hi,a⟩) (mem_filter.mpr ⟨hj,b⟩) (Sum.inl.inj hh)
  · contradiction
  · contradiction
  · exact right (mem_filter.mpr ⟨hi,a⟩) (mem_filter.mpr ⟨hj,b⟩) (Sum.inr.inj hh)

theorem split_family {F : Finset (Fin m → Fin k)} {G : Finset (Fin m → Fin l)}
    (left : perfect k F) (right : perfect l G) (space : k+l ≤ m) (pos : 0 < l) :
    ∃ H : Finset (Fin m → Fin (k+l)),
      H.card ≤ m * (F.card * G.card) ∧ perfect (k+l) H := by
  let build (z : Fin m × (Fin m → Fin k) × (Fin m → Fin l)) :=
    splice z.1 z.2.1 z.2.2
  refine ⟨(univ ×ˢ F ×ˢ G).image build,?_,?_⟩
  · apply card_image_le.trans
    rw [card_product,card_product,card_univ,Fintype.card_fin]
  · intro S h
    obtain ⟨T,sub,eq⟩ := exists_superset_card_eq h (by rwa [Fintype.card_fin])
    obtain ⟨t,a,b⟩ := split_at T eq pos
    obtain ⟨f,hf,injf⟩ := left _ a.le
    obtain ⟨g,hg,injg⟩ := right _ b.le
    refine ⟨build (t,f,g),mem_image_of_mem _ (mem_product.mpr
      ⟨mem_univ _,mem_product.mpr ⟨hf,hg⟩⟩),?_⟩
    exact (splice_inj T t f g injf injg).mono sub

theorem compose_family {F : Finset (P → Fin m)} {G : Finset (Fin m → Fin k)}
    (first : perfect w F) (second : perfect w G) :
    ∃ H : Finset (P → Fin k), H.card ≤ F.card * G.card ∧ perfect w H := by
  let build (z : (P → Fin m) × (Fin m → Fin k)) := z.2 ∘ z.1
  refine ⟨(F ×ˢ G).image build,?_,?_⟩
  · apply card_image_le.trans
    rw [card_product]
  · intro S h
    obtain ⟨f,hf,injf⟩ := first _ h
    obtain ⟨g,hg,injg⟩ := second (S.image f) (card_image_le.trans h)
    refine ⟨build (f,g),mem_image_of_mem _ (mem_product.mpr ⟨hf,hg⟩),?_⟩
    intro x hx y hy he
    exact injf hx hy (injg (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)

theorem compressed (m w : ℕ) (hm : 1 < m) (hw : 0 < w) :
    ∃ (M : ℕ) (F : Finset (Fin m → Fin M)),
      (2*w^2 ≤ M ∧ M < 4*w^2) ∧ F.card ≤ m*(4*w^2) ∧ perfect w F := by
  obtain ⟨a,b,c,num,_,bounds,seeds,good⟩ :=
    compress_family (Fin m) w (by rwa [Fintype.card_fin]) hw
  let build (s : Bits (a+b)) (i : Fin m) := num (toeplitz s (c i))
  refine ⟨2^b,univ.image build,bounds,?_,?_⟩
  · rw [Fintype.card_fin] at seeds
    exact card_image_le.trans (by rw [card_univ]; exact seeds.le)
  · intro S h
    obtain ⟨s,hs⟩ := good S h
    exact ⟨build s,mem_image_of_mem _ (mem_univ _),hs⟩

/-- All polynomial costs at a node are paid by the factors (36k)^6
and (36l)^6 left in the two inductive bounds. -/
theorem node_bound {x y M : ℕ} (hm : m ≤ 36*w^2) (hM : M ≤ 4*w^2)
    (vk : w ≤ 3*k) (vl : w ≤ 3*l) (split : k+l = w)
    (left : x * (36*k)^6 ≤ (36^6)^k) (right : y * (36*l)^6 ≤ (36^6)^l) :
    m*(4*w^2) * (M*(x*y)) * (36*w)^6 ≤ (36^6)^w := by
  have small : 4*36*w*w ≤ (36*k)*(36*l) := by
    calc
      _ = (4*36)*(w*w) := by ring
      _ ≤ (4*36)*((3*k)*(3*l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul vk vl)
      _ = _ := by ring
  calc
    _ ≤ 36*w^2*(4*w^2) * (4*w^2*(x*y)) * (36*w)^6 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hm)
        (Nat.mul_le_mul_right _ hM))
    _ = (36*4*4) * ((w^6)*(36*w)^6*(x*y)) := by ring
    _ ≤ 4^6 * ((w^6)*(36*w)^6*(x*y)) := Nat.mul_le_mul_right _ (by decide)
    _ = (4*36*w*w)^6 * (x*y) := by ring
    _ ≤ ((36*k)*(36*l))^6 * (x*y) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)
    _ = x*(36*k)^6 * (y*(36*l)^6) := by ring
    _ ≤ (36^6)^k * (36^6)^l := Nat.mul_le_mul left right
    _ = _ := by rw [← pow_add,split]

/-- The factor on the left reserves enough room for both selections
at the next larger node. The same domain is given to both children,
by evaluating only on the indicated side of the threshold. -/
theorem square_hash (w m : ℕ) (hw : 0 < w) (hm : m ≤ 36*w^2) :
    ∃ H : Finset (Fin m → Fin w), H.card * (36*w)^6 ≤ (36^6)^w ∧ perfect w H := by
  induction w using Nat.strong_induction_on generalizing m with
  | h w ih =>
    by_cases one : w = 1
    · subst w
      refine ⟨{fun _ => 0},by simp,?_⟩
      intro S h
      exact ⟨fun _ => 0,mem_singleton_self _,fun x hx y hy _ =>
        card_le_one.mp h x hx y hy⟩
    by_cases tiny : m ≤ 1
    · refine ⟨{fun _ => ⟨0,hw⟩},?_,?_⟩
      · rw [card_singleton,one_mul,← pow_mul,Nat.mul_comm 6 w,pow_mul]
        apply Nat.pow_le_pow_left
        have h : w ≤ 36^(w-1) := by
          have big : w-1 < 36^(w-1) :=
            lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
          omega
        exact (Nat.mul_le_mul_left 36 h).trans (by rw [← pow_succ',Nat.sub_add_cancel hw])
      · intro S _
        refine ⟨_,mem_singleton_self _,?_⟩
        intro x _ y _ _
        exact Fin.ext (by omega)
    let k := w/2
    let l := w-k
    have split : k+l = w := by omega
    have vk : w ≤ 3*k := by omega
    have vl : w ≤ 3*l := by omega
    obtain ⟨M,F,range',cardF,injF⟩ := compressed m w (by omega) hw
    have small (i : ℕ) (hi : w ≤ 3*i) : M ≤ 36*i^2 := by
      calc
        M ≤ 4*w^2 := range'.2.le
        _ ≤ 4*(3*i)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
        _ = _ := by ring
    obtain ⟨G,cardG,injG⟩ := ih k (by omega) M (by omega) (small k vk)
    obtain ⟨H,cardH,injH⟩ := ih l (by omega) M (by omega) (small l vl)
    have room : k+l ≤ M := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) w
      omega
    have merged := split_family injG injH room (by omega)
    rw [split] at merged
    obtain ⟨A,cardA,injA⟩ := merged
    obtain ⟨B,cardB,injB⟩ := compose_family injF injA
    refine ⟨B,?_,injB⟩
    exact (Nat.mul_le_mul_right _ (cardB.trans (Nat.mul_le_mul cardF cardA))).trans
      (node_bound hm range'.2.le vk vl split cardG cardH)

/-- Section 5, existence and size of the perfect hash family.
The bit length L equals ⌈log₂(2n)⌉. Each subset may use a different
member. This establishes a bound on the number of maps, not a running
time bound for listing or evaluating their descriptions. -/
theorem perfect_hash (n w : ℕ) (hw : 1 ≤ w) (hn : w ≤ n) :
    ∃ (L : ℕ) (H : Finset (Fin n → Fin w)),
      (2^(L-1) < 2*n ∧ 2*n ≤ 2^L) ∧
      H.card ≤ (2*(w^2*L))^2 * (4*w^2) * 2^(36*w) ∧ perfect w H := by
  obtain ⟨r,lo,hi⟩ := width (2*n) (by omega)
  obtain ⟨b,F,range',cardF,injF⟩ :=
    first_hash (Fin n) (r+1) w (by rw [Fintype.card_fin]; omega) (by omega) hw
  obtain ⟨G,cardG,injG⟩ := square_hash w (2^b) hw (by omega)
  obtain ⟨H,cardH,injH⟩ := compose_family (w := w) (F := F) injF injG
  refine ⟨r+1,H,⟨lo,hi⟩,cardH.trans (Nat.mul_le_mul cardF ?_),injH⟩
  have pos : 0 < (36*w)^6 := Nat.pow_pos (Nat.mul_pos (by decide) hw)
  have size := (Nat.le_mul_of_pos_right G.card pos).trans cardG
  rw [pow_mul]
  exact size.trans (Nat.pow_le_pow_left (by decide) _)

#print axioms split_family
#print axioms square_hash
#print axioms perfect_hash

end
end Hazard.Hash
