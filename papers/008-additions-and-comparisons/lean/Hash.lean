import Collision
namespace Astra
noncomputable section
open Classical Finset
variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

lemma sum_tiny (f : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (d : ℕ)
    (h : ∀ s < d, 4^(s+1) * f s ≤ n) : ∑ s ∈ range d, f s < n := by
  induction d generalizing f with
  | zero => simpa using hn
  | succ d ih =>
    have he := ih (fun s => 4 * f (s+1)) (by
      intro s hs
      rw [← mul_assoc,← pow_succ]
      exact h _ (by omega))
    rw [← mul_sum] at he
    have hh := h 0 (by omega)
    rw [sum_range_succ']
    norm_num at hh
    omega

abbrev subsetsOf (I : Type) [Fintype I] (s : ℕ) := ↥(univ.powersetCard s : Finset (Finset I))
abbrev bucket (B : Type) [Fintype B] (s : ℕ) := Fin 4 → subsetsOf B (s/2)

def box {s : ℕ} (T : bucket B s) : Finset (Fin 4 → B) :=
  univ.filter fun v => ∀ a, v a ∈ (T a).val

lemma box_size {s : ℕ} (T : bucket B s) : (box T).card ≤ (s/2)^4 := by
  let f : (box T) → ((a : Fin 4) → (T a).val) :=
    fun v a => ⟨v.val a,(mem_filter.mp v.property).2 a⟩
  have hi : Function.Injective f := by
    intro v w h
    exact Subtype.ext (funext fun a => congrArg Subtype.val (congrFun h a))
  have he (a) : (T a).val.card = s/2 := (mem_powersetCard.mp (T a).property).2
  simpa only [Fintype.card_coe,Fintype.card_pi,he,prod_const,card_univ,
    Fintype.card_fin] using Fintype.card_le_of_injective f hi

def collisions (I B : Type) [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] (s : ℕ) :=
  (univ : Finset (subsetsOf I s × bucket B s)).biUnion fun p => allIn p.1.val (box p.2)

lemma collision_bound [Nonempty B] {s : ℕ} (hp : 0 < s) (hb : s ≤ Fintype.card B)
    (hs : 256 * Fintype.card I * s ≤ Fintype.card B ^ 2) :
    4^s * (collisions I B s).card ≤ Fintype.card (I → Fin 4 → B) := by
  let b := Fintype.card B
  let X := I → Fin 4 → B
  let J := subsetsOf I s × bucket B s
  let A (p : J) := allIn p.1.val (box p.2)
  have he (p : J) : (A p).card * (b^4)^s ≤ ((s/2)^4)^s * Fintype.card X := by
    have h := box_count p.1.val (box p.2)
    rw [(mem_powersetCard.mp p.1.property).2,Fintype.card_fun (α:=Fin 4),
      Fintype.card_fin] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (box_size _) _))
  have hc : (collisions I B s).card * (b^4)^s ≤
      Fintype.card J * (((s/2)^4)^s * Fintype.card X) := by
    refine (Nat.mul_le_mul_right _ (card_biUnion_le (s:=univ) (t:=A))).trans ?_
    rw [sum_mul]
    simpa only [card_univ,smul_eq_mul] using
      sum_le_card_nsmul univ (fun p => (A p).card * (b^4)^s) _ (fun p _ => he p)
  have hj : Fintype.card J = (Fintype.card I).choose s * (b.choose (s/2))^4 := by
    simp [J,subsetsOf,bucket,b,Fintype.card_fun,card_powersetCard]
  have hq := collision_small hp (show 2*(s/2) ≤ s by omega) hb hs
  rw [← hj] at hq
  have hpos : 0 < b := Fintype.card_pos
  apply le_of_mul_le_mul_right _ (show (0:ℕ) < (b^4)^s by positivity)
  calc
    _ = 4^s * ((collisions I B s).card * (b^4)^s) := by ring
    _ ≤ 4^s * (Fintype.card J * (((s/2)^4)^s * Fintype.card X)) := Nat.mul_le_mul_left _ hc
    _ = ((4^s * Fintype.card J) * ((s/2)^4)^s) * Fintype.card X := by ring
    _ ≤ _ := by rw [mul_comm (Fintype.card (I → Fin 4 → B))]; exact Nat.mul_le_mul_right _ hq

def Separates (y : I → Fin 4 → B) (d : ℕ) :=
  ∀ S : Finset I, 0 < S.card → S.card ≤ d →
    ∃ a : Fin 4, ∃ l : B, (S.filter fun i => y i a = l).card = 1

lemma few_buckets (S : Finset I) (f : I → B)
    (h : ∀ l, (S.filter fun i => f i = l).card ≠ 1) :
    (S.image f).card ≤ S.card/2 := by
  have hh : ∑ _l ∈ S.image f, 2 ≤ S.card := by
    conv_rhs => rw [card_eq_sum_card_fiberwise (f:=f) (t:=S.image f)
      (fun i hi => mem_image_of_mem f hi)]
    apply sum_le_sum
    intro l hl
    obtain ⟨i,hi,he⟩ := mem_image.mp hl
    have hx : 0 < (S.filter fun j => f j = l).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
    specialize h l
    omega
  rw [sum_const,smul_eq_mul] at hh
  omega

theorem separating_hashes (I B : Type) [Fintype I] [Fintype B] [Nonempty B]
    [DecidableEq I] [DecidableEq B] {d : ℕ}
    (hb : d ≤ Fintype.card B) (hs : 256 * Fintype.card I * d ≤ Fintype.card B ^ 2) :
    ∃ y : I → Fin 4 → B, Separates y d := by
  let U := (range d).biUnion fun s => collisions I B (s+1)
  have he : U.card < Fintype.card (I → Fin 4 → B) := by
    refine card_biUnion_le.trans_lt (sum_tiny _ Fintype.card_pos d ?_)
    intro s h
    exact collision_bound (by omega) (by omega)
      ((Nat.mul_le_mul_left _ (show s+1 ≤ d by omega)).trans hs)
  have hn : ∃ y, y ∉ U := by
    by_contra! h
    rw [eq_univ_of_forall h,card_univ] at he
    exact lt_irrefl _ he
  obtain ⟨y,hy⟩ := hn
  refine ⟨y,?_⟩
  intro S hp hd
  by_contra! h
  have hx (a : Fin 4) : ∃ T : subsetsOf B (S.card/2), ∀ i ∈ S, y i a ∈ T.val := by
    let f := fun i => y i a
    obtain ⟨T,ht,hu,hc⟩ := exists_subsuperset_card_eq (subset_univ (S.image f))
      (few_buckets S f (h a)) (by rw [card_univ]; omega)
    exact ⟨⟨T,mem_powersetCard.mpr ⟨hu,hc⟩⟩,fun i hi => ht (mem_image_of_mem f hi)⟩
  choose T ht using hx
  apply hy
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp]
  let s : subsetsOf I S.card := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  exact mem_biUnion.mpr ⟨(s,T),mem_univ _,mem_filter.mpr ⟨mem_univ _,
    fun i hi => mem_filter.mpr ⟨mem_univ _,fun a => ht a i hi⟩⟩⟩

#print axioms separating_hashes
end
end Astra
