import Hankel
namespace Astra.Cert.Ternary
noncomputable section
open Classical Finset
variable {X J K L : Type} [Fintype L] [Fintype J] [Fintype K] {d h : ℕ}

abbrev Sym := Option (Fin 3)
abbrev Pattern4 (d : ℕ) := Fin d → Sym
abbrev Address (d : ℕ) := Fin d → Fin 3

def leaf (i x : Sym) : ℤ := if x = none ∨ x = i then 1 else 0
def coeff (i : Sym) (z : Fin 3) : ℤ := if i = none then -1 else if i = some z then 1 else 0

lemma leaf_rule (x y : Sym) (z : Fin 3) : contract leaf (fun y i => leaf i y) coeff y x z =
    (if x = none ∨ x = some z then (1:ℤ) else 0) * (if y = none ∨ y = some z then 1 else 0) -
    (if x = none then 1 else 0) * (if y = none then 1 else 0) := by
  simp only [contract,Fintype.sum_option,coeff,Option.some_ne_none,Option.some.injEq,if_false]
  rw [sum_eq_single z]
  · simp [leaf]; split_ifs <;> norm_num
  · intro j _ hj
    simp [hj]
  · simp

def loc (s : Finset (Fin d)) (u : s → Fin 3) : Pattern4 d :=
  fun i => if h : i ∈ s then some (u ⟨i,h⟩) else none

def address (s : Finset (Fin d)) (u : s → Fin 3) (v : ↥(sᶜ) → Fin 3) : Address d :=
  fun i => if h : i ∈ s then u ⟨i,h⟩ else v ⟨i,mem_compl.mpr h⟩

lemma loc_support (s : Finset (Fin d)) (u : s → Fin 3) (i : Fin d) :
    loc s u i ≠ none ↔ i ∈ s := by simp [loc]

lemma loc_inj (s : Finset (Fin d)) : Function.Injective (loc s) := by
  intro u v he
  funext i
  simpa [loc,i.property] using congrFun he i.val

lemma on_diag (H : Address d → ℤ) (s : Finset (Fin d)) (u : s → Fin 3) (v : ↥(sᶜ) → Fin 3) :
    kernel leaf (fun y i => leaf i y) coeff H (loc sᶜ v) (loc s u) = H (address s u v) := by
  have he (i : Fin d) (z : Fin 3) :
      contract leaf (fun y j => leaf j y) coeff (loc sᶜ v i) (loc s u i) z =
        if address s u v i = z then 1 else 0 := by
    rw [leaf_rule]
    by_cases h : i ∈ s <;> simp [loc,address,h]
  rw [single_kernel _ _ _ _ _ _ (address s u v) 1
      (fun i => (he _ _).trans (if_pos rfl))
      (fun i j h => (he _ _).trans (if_neg (Ne.symm h))),one_pow,one_mul]

lemma off_diag (H : Address d → ℤ) (s t : Finset (Fin d)) (hs : s.card = t.card)
    (hn : s ≠ t) (u : t → Fin 3) (v : ↥(sᶜ) → Fin 3) :
    kernel leaf (fun y i => leaf i y) coeff H (loc sᶜ v) (loc t u) = 0 := by
  obtain ⟨i,hi,hj⟩ := not_subset.mp (show ¬s ⊆ t from
    fun h => hn (eq_of_subset_of_card_le h hs.ge))
  apply sum_eq_zero
  intro z _
  have hz : contract leaf (fun y j => leaf j y) coeff (loc sᶜ v i) (loc t u i) (z i) = 0 := by
    rw [leaf_rule]
    simp [loc,hi,hj]
  rw [prod_eq_zero (mem_univ i) hz,zero_mul]

structure Pack (L J K : Type) (d : ℕ) where
  S : L → Finset (Fin d)
  distinct : Function.Injective S
  equal : ∀ a b, (S a).card = (S b).card
  u : ∀ l, J ↪ (S l → Fin 3)
  v : ∀ l, K ↪ (↥((S l)ᶜ) → Fin 3)

lemma pack_exists (hh : Fintype.card L ≤ (2*h).choose h) (hj : Fintype.card J ≤ 3^h)
    (hk : Fintype.card K ≤ 3^h) : Nonempty (Pack L J K (2*h)) := by
  let E := (univ : Finset (Fin (2*h))).powersetCard h
  let f := Function.Embedding.nonempty_of_card_le (α:=L) (β:=E)
    (by simpa [E,card_powersetCard] using hh)
  let S := fun l => (f.some l).val
  have hs (l) : (S l).card = h := (mem_powersetCard.mp (f.some l).property).2
  have hc (l) : ((S l)ᶜ).card = h := by rw [card_compl,hs,Fintype.card_fin]; omega
  refine ⟨⟨S,Subtype.val_injective.comp f.some.injective,fun a b => (hs a).trans (hs b).symm,
    fun l => Function.Embedding.nonempty_of_card_le ?_ |>.some,
    fun l => Function.Embedding.nonempty_of_card_le ?_ |>.some⟩⟩
  · simpa [Fintype.card_fun,hs] using hj
  · simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hc] using hk

namespace Pack
variable (p : Pack L J K d)
def src (a : L × J) := loc (p.S a.1) (p.u a.1 a.2)
def dst (a : L × K) := loc (p.S a.1)ᶜ (p.v a.1 a.2)
def slot (l : L) (a : J × K) := address (p.S l) (p.u l a.1) (p.v l a.2)

lemma src_inj : Function.Injective p.src := by
  rintro ⟨l,i⟩ ⟨l',i'⟩ he
  have hs : p.S l = p.S l' := by
    ext a
    exact (loc_support _ (p.u l i) a).symm.trans
      ((iff_of_eq (congrArg (fun z => z ≠ none) (congrFun he a))).trans (loc_support _ (p.u l' i') a))
  obtain rfl := p.distinct hs
  exact Prod.ext rfl ((p.u l).injective (loc_inj _ he))

lemma slot_inj (l : L) : Function.Injective (p.slot l) := by
  intro a b he
  apply Prod.ext
  · apply (p.u l).injective
    funext i
    simpa [slot,address,i.property] using congrFun he i.val
  · apply (p.v l).injective
    funext i
    have hi := mem_compl.mp i.property
    simpa [slot,address,hi] using congrFun he i.val

theorem packed_cost (H : Address d → ℤ) (f : L × J → X → ℤ) (w : ℕ) :
    Proves (VectorOK w f)
      (VectorOK w (fun a : L × K => fun x => ∑ j, H (p.slot a.1 (j,a.2)) * f (a.1,j) x))
      (w + tensorCost d 4 w) := by
  let M := fun a b => kernel leaf (fun y i => leaf i y) coeff H (p.dst a) (p.src b)
  have he (a : L × K) (x : X) :
      (∑ b, M a b * f b x) = ∑ j, H (p.slot a.1 (j,a.2)) * f (a.1,j) x := by
    rw [Fintype.sum_prod_type,sum_eq_single a.1]
    · apply sum_congr rfl
      intro i _
      unfold M dst src slot
      rw [on_diag]
    · intro l _ hl
      apply sum_eq_zero
      intro j _
      unfold M dst src
      rw [off_diag _ _ _ (p.equal _ _) (fun h => hl (p.distinct h.symm)),zero_mul]
    · simp
  have h := encoded_cost leaf (fun y i => leaf i y) coeff H p.src p.dst p.src_inj
    (r:=4) (by simp [Sym]) (by simp [Sym]) (by simp [Sym]) (by decide)
    M (fun _ _ => rfl) f w
  simp_rw [he] at h
  exact h
end Pack
#print axioms Pack.packed_cost
end
end Astra.Cert.Ternary
