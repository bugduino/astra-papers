import DirectCompile
import DirectGraphs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! The balanced partition construction in Section 8, including exact
ordered edge semantics on all Boolean inputs. -/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {k c t s : ℕ}

def Holds (K : Finset V) (x : V × V → Bool) :=
  ∀ e, clique K e = true → x e = true

def HasClique (k : ℕ) (x : V × V → Bool) :=
  ∃ K : Finset V, K.card = k ∧ Holds K x

def Colorable (c : ℕ) (x : V × V → Bool) :=
  ∃ χ : V → Fin c, ∀ e, x e = true → color χ e = true

def Solves (k c : ℕ) (C : Circuit (V × V) s) :=
  ∀ x, (HasClique k x → C.eval x = 1) ∧ (Colorable c x → C.eval x = 0)

def Exact (k : ℕ) (C : Circuit (V × V) s) :=
  ∀ x, C.eval x = if HasClique k x then 1 else 0

theorem Solves.separates {C : Circuit (V × V) s} (h : Solves k c C)
    (K : Finset V) (χ : V → Fin c) (hK : K.card = k) :
    C.eval (color χ) < C.eval (clique K) := by
  rw [(h (color χ)).2 ⟨χ,fun _ => id⟩,(h (clique K)).1 ⟨K,hK,fun _ => id⟩]
  exact zero_lt_one

theorem Holds.mono {K L : Finset V} {x : V × V → Bool} (h : Holds K x)
    (hsub : L ⊆ K) : Holds L x := by
  intro e he
  obtain ⟨hne,hx,hy⟩ := (clique_iff _ _).mp he
  exact h e ((clique_iff _ _).mpr ⟨hne,hsub hx,hsub hy⟩)

theorem excludes {K : Finset V} {x : V × V → Bool} (h : Holds K x)
    (hcol : Colorable c x) : K.card ≤ c := by
  obtain ⟨χ,hχ⟩ := hcol
  have hi : Set.InjOn χ K := by
    intro a ha b hb he
    by_contra hne
    exact (color_iff χ (a,b)).mp (hχ _ (h _ ((clique_iff _ _).mpr ⟨hne,ha,hb⟩))) he
  rw [← card_image_iff.mpr hi]
  simpa using card_le_univ (K.image χ)

def edges (K : Finset V) :=
  (K ×ˢ K).filter (fun e => e.1 ≠ e.2)

theorem holds_iff (K : Finset V) (x : V × V → Bool) :
    Holds K x ↔ ∀ e ∈ edges K, x e = true := by
  have he (e) : clique K e = true ↔ e ∈ edges K := by
    simp [edges,and_assoc,and_comm,and_left_comm]
  simp only [Holds,he]

/-- Compile a covering family. The cardinality constraint ensures
rejection of every c-colorable graph. -/
theorem compile_cover (A : Finset (Finset V)) (hcard : ∀ L ∈ A, L.card = c+1)
    (hcover : ∀ K : Finset V, K.card = k → ∃ L ∈ A, L ⊆ K) :
    ∃ (s : ℕ) (C : Circuit (V × V) s), Boolean C ∧ Solves k c C ∧
      (k = c+1 → Exact k C) ∧ s ≤ A.card * ((c+1)^2 + 1) := by
  obtain ⟨s,C,hs,hb,he⟩ := compile_dnf A edges
  have hit {x} (hp : HasClique k x) : ∃ L ∈ A, ∀ e ∈ edges L, x e = true := by
    obtain ⟨K,hK,hx⟩ := hp
    obtain ⟨L,hL,hsub⟩ := hcover _ hK
    exact ⟨L,hL,(holds_iff _ _).mp (hx.mono hsub)⟩
  refine ⟨s,C,hb,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      rw [he,if_pos (hit hx)]
    · intro hcol
      rw [he,if_neg]
      rintro ⟨L,hL,hx⟩
      have h := excludes ((holds_iff _ _).mpr hx) hcol
      rw [hcard _ hL] at h
      omega
  · intro hk x
    rw [he]
    split
    · next h =>
      obtain ⟨L,hL,hx⟩ := h
      rw [if_pos (show HasClique k x from ⟨L,(hcard L hL).trans hk.symm,
        (holds_iff _ _).mpr hx⟩)]
    · next h => rw [if_neg (fun hp => h (hit hp))]
  · rw [hs]
    calc
      _ ≤ ∑ _ ∈ A, ((c+1)^2 + 1) := by
        refine sum_le_sum ?_
        intro L hL
        have h : (edges L).card ≤ (L ×ˢ L).card := card_filter_le _ _
        rw [card_product,hcard _ hL] at h
        rw [sq]
        exact Nat.add_le_add_right h _
      _ = _ := by rw [sum_const,smul_eq_mul]

variable [Fintype V]

/-- Number vertices from zero and deal them cyclically into t parts. -/
def bucket (ht : 0 < t) (v : V) : Fin t :=
  ⟨(Fintype.equivFin V v).val % t, Nat.mod_lt _ ht⟩

def part (ht : 0 < t) (i : Fin t) : Finset V :=
  univ.filter (fun v => bucket ht v = i)

theorem balanced (ht : 0 < t) (i : Fin t) :
    Fintype.card V / t ≤ (part ht i : Finset V).card ∧
      (part ht i : Finset V).card ≤ Fintype.card V / t + 1 := by
  let N := Fintype.card V
  let e := Fintype.equivFin V
  constructor
  · let code : Fin (N/t) → Fin N := fun j =>
      ⟨i.val + t * j.val, calc
        _ < t * (j.val+1) := by rw [Nat.mul_succ]; omega
        _ ≤ t * (N/t) := Nat.mul_le_mul_left _ j.isLt
        _ ≤ _ := Nat.mul_div_le _ _⟩
    let f := fun j => e.symm (code j)
    have hi : Function.Injective f := by
      intro j j' h
      have hh := congrArg Fin.val (e.symm.injective h)
      change i.val + t * j.val = i.val + t * j'.val at hh
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left ht (Nat.add_left_cancel hh))
    have hs : (univ.image f) ⊆ part ht i := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      apply mem_filter.mpr
      refine ⟨mem_univ _, Fin.ext ?_⟩
      change (e (e.symm (code j))).val % t = i.val
      rw [Equiv.apply_symm_apply]
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt)
    have h := card_le_card hs
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at h
    exact h
  · rw [← card_range (Fintype.card V / t + 1)]
    apply card_le_card_of_injOn (fun v => (e v).val / t)
    · intro v _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (e v).isLt.le))
    · intro v hv w hw heq
      have hr : (e v).val % t = (e w).val % t :=
        congrArg Fin.val ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
      apply e.injective
      apply Fin.ext
      change (e v).val / t = (e w).val / t at heq
      exact (Nat.mod_add_div _ _).symm.trans
        ((congrArg₂ Nat.add hr (congrArg (t * ·) heq)).trans (Nat.mod_add_div _ _))

def candidates (ht : 0 < t) (c : ℕ) : Finset (Finset V) :=
  univ.biUnion (fun i : Fin t => (part ht i).powersetCard (c+1))

theorem candidate_count (ht : 0 < t) (c : ℕ) :
    (candidates ht c : Finset (Finset V)).card ≤
    t * (Fintype.card V / t + 1).choose (c+1) := by
  conv => rhs; lhs; rw [← Fintype.card_fin t,← card_univ]
  apply card_biUnion_le_card_mul
  intro i _
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ (balanced ht i).2

theorem candidate_cover (ht : 0 < t) (hk : t * c < k)
    (K : Finset V) (hK : K.card = k) : ∃ L ∈ candidates ht c, L ⊆ K := by
  have hex : ∃ i : Fin t, c < (K.filter (fun v => bucket ht v = i)).card := by
    by_contra! h
    have hh := card_eq_sum_card_fiberwise (s := K) (t := univ) (f := bucket ht)
      (fun _ _ => mem_univ _)
    have hle : k ≤ t*c := by
      calc
        k = _ := hK.symm.trans hh
        _ ≤ ∑ _ : Fin t, c := sum_le_sum (fun i _ => h i)
        _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    exact (not_le_of_gt hk) hle
  obtain ⟨i,hi⟩ := hex
  obtain ⟨L,hsub,hc⟩ := exists_subset_card_eq hi
  refine ⟨L,mem_biUnion.mpr ⟨i,mem_univ _,mem_powersetCard.mpr ⟨?_,hc⟩⟩,
    hsub.trans (filter_subset _ _)⟩
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hsub hv)).2⟩

theorem partition_circuit (ht : 0 < t) (hk : t * c < k) :
    ∃ (s : ℕ) (C : Circuit (V × V) s), Boolean C ∧ Solves k c C ∧
      (k = c+1 → Exact k C) ∧
      s ≤ t * (Fintype.card V / t + 1).choose (c+1) * ((c+1)^2 + 1) := by
  have hcard : ∀ L ∈ (candidates ht c : Finset (Finset V)), L.card = c+1 := by
    intro L hL
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hL
    exact (mem_powersetCard.mp hi).2
  obtain ⟨s,C,hb,hsol,hex,hcnt⟩ :=
    compile_cover _ hcard (candidate_cover ht hk)
  exact ⟨s,C,hb,hsol,hex,hcnt.trans (Nat.mul_le_mul_right _ (candidate_count ht c))⟩

/-- Plain enumeration on the full vertex set, without rounding the
part size up by one. -/
theorem enumerate_cliques (k : ℕ) (hk : 0 < k) :
    ∃ (s : ℕ) (C : Circuit (V × V) s), Boolean C ∧ Solves k (k-1) C ∧
      Exact k C ∧ s ≤ (Fintype.card V).choose k * (k^2 + 1) := by
  let A := (univ : Finset V).powersetCard k
  have he : k - 1 + 1 = k := by omega
  have hcard : ∀ L ∈ A, L.card = k-1+1 := fun _ hL =>
    (mem_powersetCard.mp hL).2.trans he.symm
  have hcover : ∀ K : Finset V, K.card = k → ∃ L ∈ A, L ⊆ K :=
    fun K hK => ⟨K,mem_powersetCard.mpr ⟨subset_univ _,hK⟩,Subset.refl _⟩
  obtain ⟨s,C,hb,hsol,hex,hcnt⟩ := compile_cover A hcard hcover
  have hA : A.card = (Fintype.card V).choose k := by rw [card_powersetCard,card_univ]
  rw [hA,he] at hcnt
  exact ⟨s,C,hb,hsol,hex he.symm,hcnt⟩

end
end Comparison.Direct
