import Naming

/-!
Perfect hash families as ordered lists. Indices into the coefficient
and bit tables are computed by lookup. Neither proofs of finite
cardinality nor witnesses to the perfect hash property supply runtime data.
-/
namespace Hazard.Build.Tables
open Hash Finset
variable {P : Type} {n L w m k l : ℕ}

def labels (xs : List P) [DecidableEq P] (all : ∀ i, i ∈ xs) (le : xs.length ≤ n) : P ↪ Fin n where
  toFun i := ⟨xs.idxOf i,(List.idxOf_lt_length_iff.mpr (all i)).trans_le le⟩
  inj' := fun {i j} e => (List.idxOf_inj (all i) (all j)).mp (congrArg Fin.val e)

def words (n : ℕ) : List (Bits n) := functions [0,1] 0 (List.finRange n)

theorem words_size (n : ℕ) : (words n).length = 2^n := by
  rw [words,functions_length,List.length_finRange]
  rfl

theorem words_all (x : Bits n) : x ∈ words n :=
  functions_full _ (by decide : ∀ b : ZMod 2, b ∈ [0,1]) List.mem_finRange x

theorem words_nd (n : ℕ) : (words n).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ?_).1
  exact ⟨fun f => List.mem_iff_get.mp (words_all f),
    by rw [Fintype.card_fin,words_size,bit_count]⟩

def depth (n : ℕ) := Nat.log 2 (n-1)
def bins (w : ℕ) := 2^(depth (2*w^2)+1)

theorem interval (hm : 1 < m) : 2^depth m < m ∧ m ≤ 2^(depth m+1) := by
  have := Nat.pow_log_le_self 2 (show m-1 ≠ 0 by omega)
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m-1)
  unfold depth
  omega

theorem range_bins (hw : 0 < w) : 2*w^2 ≤ bins w ∧ bins w < 4*w^2 := by
  have ww := Nat.pow_pos (n:=2) hw
  obtain ⟨hl,hu⟩ := interval (m:=2*w^2) (by omega)
  exact ⟨hu, by unfold bins; rw [pow_succ]; omega⟩

def Perfect (w : ℕ) (H : List (P → Fin n)) : Prop :=
  ∀ S : Finset P, S.card ≤ w → ∃ h ∈ H, Set.InjOn h (S : Set P)

def shrink (m w : ℕ) (hm : 1 < m) :
    {H : List (Fin m → Fin (bins w)) //
      0 < w → H.length ≤ m*(4*w^2) ∧ Perfect w H} := by
  let a := depth m
  let b := depth (2*w^2)+1
  let enc := Naming.takeFirst (words (a+1)) (words_nd _) (by
    rw [words_size]; exact (interval hm).2 : m ≤ _)
  let num : Bits b ↪ Fin (bins w) := labels (words b) words_all (words_size b).le
  let build (s : Bits (a+b)) (i : Fin m) := num (toeplitz s (enc i))
  refine ⟨(words (a+b)).map build,fun hw => ⟨?_,?_⟩⟩
  · rw [List.length_map,words_size,pow_add]
    exact (Nat.mul_lt_mul_of_lt_of_lt (interval hm).1 (range_bins hw).2).le
  · intro S h
    have room : w^2 < 2^b := (show w^2 < 2*w^2 from by
      have : 0 < w^2 := by positivity
      omega).trans_le (range_bins hw).1
    obtain ⟨s,hs⟩ := compress w b room (S.image enc) (card_image_le.trans h)
    refine ⟨build s,List.mem_map.mpr ⟨s,words_all s,rfl⟩,?_⟩
    intro x hx y hy he
    exact enc.injective (hs (mem_image_of_mem enc hx)
      (mem_image_of_mem enc hy) (num.injective he))

def chain {F : List (P → Fin m)} {G : List (Fin m → Fin k)}
    (first : Perfect w F) (second : Perfect w G) :
    {H : List (P → Fin k) // H.length ≤ F.length * G.length ∧ Perfect w H} := by
  let build (z : (P → Fin m) × (Fin m → Fin k)) := z.2 ∘ z.1
  refine ⟨(F ×ˢ G).map build,by rw [List.length_map,List.length_product],?_⟩
  intro S h
  obtain ⟨f,hf,injf⟩ := first _ h
  obtain ⟨g,hg,injg⟩ := second (S.image f) (card_image_le.trans h)
  refine ⟨build (f,g),List.mem_map.mpr ⟨(f,g),List.mem_product.mpr ⟨hf,hg⟩,rfl⟩,?_⟩
  intro x hx y hy he
  exact injf hx hy (injg (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)

def fork {F : List (Fin m → Fin k)} {G : List (Fin m → Fin l)}
    (left : Perfect k F) (right : Perfect l G) (space : k+l ≤ m) (pos : 0 < l) :
    {H : List (Fin m → Fin (k+l)) //
      H.length ≤ m * (F.length * G.length) ∧ Perfect (k+l) H} := by
  let build (z : Fin m × (Fin m → Fin k) × (Fin m → Fin l)) :=
    splice z.1 z.2.1 z.2.2
  refine ⟨(List.finRange m ×ˢ F ×ˢ G).map build,?_,?_⟩
  · rw [List.length_map,List.length_product,List.length_product,List.length_finRange]
  · intro S h
    obtain ⟨T,sub,eq⟩ := exists_superset_card_eq h (by rwa [Fintype.card_fin])
    obtain ⟨t,a,b⟩ := split_at T eq pos
    obtain ⟨f,hf,injf⟩ := left _ a.le
    obtain ⟨g,hg,injg⟩ := right _ b.le
    refine ⟨build (t,f,g),List.mem_map.mpr ⟨(t,f,g),List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_product.mpr ⟨hf,hg⟩⟩,rfl⟩,?_⟩
    exact (splice_inj T t f g injf injg).mono sub

def square (w m : ℕ) (hw : 0 < w) (hm : m ≤ 36*w^2) :
    {H : List (Fin m → Fin w) // H.length * (36*w)^6 ≤ (36^6)^w ∧ Perfect w H} := by
  by_cases one : w = 1
  · subst w
    refine ⟨[fun _ => 0],by simp,?_⟩
    intro S h
    exact ⟨fun _ => 0,List.mem_singleton_self _,fun x hx y hy _ =>
      card_le_one.mp h x hx y hy⟩
  by_cases tiny : m ≤ 1
  · refine ⟨[fun _ => ⟨0,hw⟩],?_,?_⟩
    · simp only [List.length_singleton,one_mul]
      rw [← pow_mul,Nat.mul_comm 6 w,pow_mul]
      apply Nat.pow_le_pow_left
      have h : w ≤ 36^(w-1) := by
        have big : w-1 < 36^(w-1) :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
        omega
      exact (Nat.mul_le_mul_left 36 h).trans (by rw [← pow_succ',Nat.sub_add_cancel hw])
    · intro S _
      refine ⟨_,List.mem_singleton_self _,?_⟩
      intro x _ y _ _
      exact Fin.ext (by omega)
  let k := w/2
  let l := w-k
  have split : k+l = w := by omega
  have vk : w ≤ 3*k := by omega
  have vl : w ≤ 3*l := by omega
  have rng := range_bins hw
  let F := shrink m w (by omega)
  have small (i : ℕ) (hi : w ≤ 3*i) : bins w ≤ 36*i^2 := by
    calc
      bins w ≤ 4*w^2 := rng.2.le
      _ ≤ 4*(3*i)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
      _ = _ := by ring
  let G := square k (bins w) (by omega) (small k vk)
  let H := square l (bins w) (by omega) (small l vl)
  have room : k+l ≤ bins w := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) w
    omega
  have A := fork G.property.2 H.property.2 room (by omega)
  rw [split] at A
  let B := chain (F.property hw).2 A.property.2
  exact ⟨B.val,(Nat.mul_le_mul_right _ (B.property.1.trans
      (Nat.mul_le_mul (F.property hw).1 A.property.1))).trans
      (node_bound hm rng.2.le vk vl split G.property.1 H.property.1),B.property.2⟩
termination_by w
decreasing_by all_goals omega

def evaluate {K : Type} [Field K] (t : K) (i : Fin n) (L : ℕ) :=
  ∑ j ∈ Naming.digits n L i, t^j.val

theorem eval_eq {K : Type} [Field K] (t : K) (i : Fin n) (L : ℕ) :
    evaluate t i L = (namePoly K (Naming.digits n L i)).eval t := by
  simp [namePoly,Polynomial.eval_finset_sum,evaluate]

def initial (L w n : ℕ) (lp : 0 < L) (wp : 0 < w) (bits : n ≤ 2^L)
    (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (xs : List K) (nd : xs.Nodup) (fill : ∀ i, i ∈ xs)
    (lo : w^2*L < Fintype.card K) (hi : Fintype.card K ≤ 2*(w^2*L)) :
    {H : List (Fin n → Fin (bins w)) //
      H.length ≤ (2*(w^2*L))^2*(4*w^2) ∧ Perfect w H} := by
  have card : xs.length = Fintype.card K := by
    have he : xs.toFinset = univ := by ext; simp [fill]
    rw [← List.toFinset_card_of_nodup nd,he,card_univ]
  have low : 1 < xs.length := by
    have := Nat.mul_pos (Nat.pow_pos (n:=2) wp) lp
    omega
  let rank := labels xs fill le_rfl
  let F := shrink xs.length w low
  let build (z : K × (Fin xs.length → Fin (bins w))) (i : Fin n) :=
    z.2 (rank (evaluate z.1 i L))
  refine ⟨(xs ×ˢ F.val).map build,?_,?_⟩
  · rw [List.length_map,List.length_product,sq (2*(w^2*L)),mul_assoc]
    have le := card.le.trans hi
    exact Nat.mul_le_mul le ((F.property wp).1.trans (Nat.mul_le_mul_right _ le))
  · intro S size
    let enc : Fin n ↪ Finset (Fin L) := ⟨Naming.digits n L,Naming.different bits⟩
    obtain ⟨t,inj⟩ := eval_inj enc S size lo
    let ev (i : Fin n) := rank (evaluate t i L)
    obtain ⟨s,hs,inj'⟩ := (F.property wp).2 (S.image ev) (card_image_le.trans size)
    refine ⟨build (t,s),List.mem_map.mpr ⟨(t,s),List.mem_product.mpr ⟨fill _,hs⟩,rfl⟩,?_⟩
    intro x hx y hy he
    have ha : evaluate t x L = evaluate t y L :=
      rank.injective (inj' (mem_image_of_mem ev hx) (mem_image_of_mem ev hy) he)
    rw [eval_eq,eval_eq] at ha
    exact inj hx hy ha

open BinaryField in
def family (n w L : ℕ) (lp : 0 < L) (wp : 0 < w) (bits : n ≤ 2^L) :
    {H : List (Fin n → Fin w) //
      H.length ≤ (2*(w^2*L))^2*(4*w^2)*2^(32*w) ∧ Perfect w H} := by
  let m := Elem.modulus (w^2*L)
  have size := Elem.dimension (w^2*L) (Nat.mul_pos (Nat.pow_pos wp) lp)
  let F := initial L w n lp wp bits (Elem m) (Elem.entries m) (List.nodup_dedup _)
    Elem.mem_entries size.1 size.2
  let G := square w (bins w) wp ((range_bins wp).2.le.trans (Nat.mul_le_mul_right _ (by decide)))
  let H := chain F.property.2 G.property.2
  have large := (Nat.le_mul_of_pos_right G.val.length
    (show 0 < (36*w)^6 from Nat.pow_pos (Nat.mul_pos (by decide) wp))).trans G.property.1
  rw [pow_mul]
  exact ⟨H.val,H.property.1.trans (Nat.mul_le_mul F.property.1
    (large.trans (Nat.pow_le_pow_left (by decide) _))),H.property.2⟩

open Packing in
def hashes (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    {H : List (Hashes n k) // H.length ≤ hashLimit n k ∧ Perfect k H} := by
  have h := interval (m:=2*n) (by omega)
  let L := depth (2*n) + 1
  have size : L ≤ 2*n := by
    have := Nat.lt_two_pow_self (n:=depth (2*n))
    omega
  let H := family n k L (Nat.succ_pos _) hk (le_trans (by omega) h.2)
  refine ⟨H.val,H.property.1.trans ?_,H.property.2⟩
  unfold hashLimit
  gcongr <;> omega

open Packing in
def smallHashes (n b : ℕ) (hb : 0 < b) (hn : n ≤ 2^(2^b)) (v : ℕ) :
    {H : Finset (Fin n → Fin (v+1)) // Local n b v H} := by
  by_cases light : v ≤ b
  · refine ⟨{fun _ => 0},?_,?_⟩
    · simp [Nat.one_le_pow]
    · intro S hs
      exact ⟨_,mem_singleton_self _,fun _ => (card_filter_le _ _).trans (hs.le.trans light)⟩
  have pos : 0 < v := by omega
  let F := family n v (2^b) (Nat.pow_pos (by decide)) pos hn
  let up (f : Fin n → Fin v) := fun i => (f i).castSucc
  refine ⟨(F.val.map up).toFinset,?_,?_⟩
  · have val : v ≤ 2^v := Nat.lt_two_pow_self.le
    have vv : v^2 ≤ 2^(v+v) := by rw [sq,pow_add]; exact Nat.mul_le_mul val val
    have a1 : 2*(v^2*2^b) ≤ 2^(1+(v+v+b)) := by
      rw [pow_add,pow_one,pow_add _ (v+v)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ vv)
    have a2 : 4*v^2 ≤ 2^(2+(v+v)) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ vv
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    refine F.property.1.trans ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left a1 _) a2)).trans ?_)
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro S hs
    obtain ⟨h,hh,inj⟩ := F.property.2 S hs.le
    exact ⟨up h,List.mem_toFinset.mpr (List.mem_map.mpr ⟨h,hh,rfl⟩),fun t => batch
      (f := fun i => (h i).val) (fun _ hx _ hy e => inj hx hy (Fin.ext e)) hb t⟩

#print axioms square
#print axioms hashes
#print axioms smallHashes

#guard (hashes 1 1 (by decide) (by decide)).val.length == 4

end Hazard.Build.Tables
