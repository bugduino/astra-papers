import Radices
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I B : Type} [Fintype I] [Fintype B] [Radix I] [Radix B] [DecidableEq B] {q t : ℕ}

def ordinal {Y : Type} [Fintype Y] (key : Y → ℕ) (hinj : Function.Injective key) (S : Finset Y) :
    S ↪ Fin S.card where
  toFun i := ⟨indexAt key S i.val,card_lt_card (filter_ssubset.mpr ⟨i.val,i.property,lt_irrefl _⟩)⟩
  inj' := by
    intro x y he
    have hh := congrArg Fin.val he
    apply Subtype.ext
    apply hinj
    rcases lt_trichotomy (key x.val) (key y.val) with h|h|h
    · exact False.elim ((index_mono x.property h).ne hh)
    · exact h
    · exact False.elim ((index_mono y.property h).ne hh.symm)

def bin (f : I → B) (b : B) := univ.filter fun i => f i = b
def chunks (t : ℕ) (f : I → B) (b : B) := (bin f b).card / t + 1
abbrev Chunk (t : ℕ) (f : I → B) := (b : B) × Fin (chunks t f b)

lemma room_bins (ht : 0 < t) (f : I → B)
    (hq : Fintype.card B + Fintype.card I / t ≤ q) :
    Fintype.card (Chunk t f) ≤ q := by
  have he : Fintype.card I = ∑ b, (bin f b).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
  have h1 : (∑ b, (bin f b).card / t) * t ≤ Fintype.card I := by
    rw [he,sum_mul]
    exact sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)
  simp only [Chunk,Fintype.card_sigma,Fintype.card_fin,chunks,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul]
  have := (Nat.le_div_iff_mul_le ht).mpr h1
  omega

def slot (ht : 0 < t) (f : I → B) (hq : Fintype.card B + Fintype.card I / t ≤ q) :
    Chunk t f ↪ Fin q :=
  let key := fun z : Chunk t f => Nat.pair (Radix.key B z.1) z.2.val
  have hi : Function.Injective key := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    obtain ⟨u,v⟩ := Nat.pair_eq_pair.mp he
    have bc : b = c := Radix.inj B u
    subst c; exact congrArg (Sigma.mk b) (Fin.ext v)
  let el := ordinal key hi univ
  have le : (univ : Finset (Chunk t f)).card ≤ q := by rw [card_univ]; exact room_bins ht f hq
  ⟨fun z => Fin.castLE le (el ⟨z,mem_univ _⟩), by
    intro x y h
    have := congrArg Fin.val h
    exact congrArg Subtype.val (el.injective (Fin.ext this))⟩

def sequenceNo (f : I → B) (i : I) := indexAt (Radix.key I) (bin f (f i)) i
lemma below (f : I → B) (i : I) : sequenceNo f i < (bin f (f i)).card :=
  card_lt_card (filter_ssubset.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,lt_irrefl _⟩)

def address (f : I → B) (t : ℕ) (i : I) : Chunk t f :=
  ⟨f i,⟨sequenceNo f i / t,Nat.lt_succ_of_le (Nat.div_le_div_right (below f i).le)⟩⟩

def orderedBins (ht : 0 < t) (f : I → B) (hq : Fintype.card B + Fintype.card I / t ≤ q) :=
  slot ht f hq ∘ address f t

lemma bin_law (ht : 0 < t) (f : I → B) (hq : Fintype.card B + Fintype.card I / t ≤ q) :
    let g := orderedBins ht f hq
    (∀ i j, g i = g j → f i = f j) ∧ ∀ l, (univ.filter fun i => g i = l).card ≤ t := by
  intro g
  have hf (i j) (h : g i = g j) : f i = f j :=
    congrArg Sigma.fst ((slot ht f hq).injective h)
  refine ⟨hf,fun l => ?_⟩
  let T := univ.filter fun i => g i = l
  let rem' : T → Fin t := fun i => ⟨sequenceNo f i.val % t,Nat.mod_lt _ ht⟩
  have hinj : Function.Injective rem' := by
    intro i j hh
    have he := (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
    have hv : sequenceNo f i.val / t = sequenceNo f j.val / t :=
      congrArg (fun z : Chunk t f => z.2.val) ((slot ht f hq).injective he)
    have hrem : sequenceNo f i.val % t = sequenceNo f j.val % t := congrArg Fin.val hh
    have eq : sequenceNo f i.val = sequenceNo f j.val :=
      by rw [← Nat.mod_add_div (sequenceNo f i.val) t,hrem,hv,Nat.mod_add_div]
    have h := hf _ _ he
    unfold sequenceNo at eq
    rw [h] at eq
    have hi : i.val ∈ bin f (f j.val) := mem_filter.mpr ⟨mem_univ _,h⟩
    have hj : j.val ∈ bin f (f j.val) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have same := (ordinal _ (Radix.inj I) _).injective
      (show ordinal _ (Radix.inj I) _ ⟨_,hi⟩ = ordinal _ (Radix.inj I) _ ⟨_,hj⟩ from Fin.ext eq)
    have same' := congrArg Subtype.val same
    exact Subtype.ext same'
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective rem' hinj
#print axioms bin_law
end
end Astra.Finite
