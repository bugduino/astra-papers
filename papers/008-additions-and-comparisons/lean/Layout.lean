import MatrixField
import Routes
namespace Astra
noncomputable section
open Classical Finset

/-- Dimensions of the table, distance check, lists, and local matrix fields. -/
structure Layout where
  r : ℕ
  q : ℕ
  m : ℕ
  w : ℕ
  d : ℕ
  l : ℕ
  k : ℕ
  t : ℕ
  b : ℕ
  a : ℕ
  v : ℕ
  rp : 0 < r
  wp : 0 < w
  rect : r*r = m*w

namespace Layout
variable (s : Layout)
abbrev Pos := Fin s.r × Fin s.r
abbrev Tags := Fin s.r → Fin 4 → Fin s.q
abbrev Names := Fin s.m → Fin s.d → Fin s.l
abbrev Data := FieldData s.k s.t s.b s.a
abbrev Header := s.Tags × s.Names × s.Data
abbrev Sums := Fin s.r → Fin 4 × Fin s.q → Fin (2^9)
abbrev Values := (s.Sums × s.Sums) × (Fin s.l → Fin s.b × Fin s.a → Fin (2^s.v))

def key (i : s.Pos) : ℕ := (finProdFinEquiv i).val
def base : s.Pos := (⟨0,s.rp⟩,⟨0,s.rp⟩)
lemma key_inj : Function.Injective s.key := Fin.val_injective.comp finProdFinEquiv.injective

def group (i : s.Pos) : Fin s.m := ⟨s.key i / s.w,by
  rw [Nat.div_lt_iff_lt_mul s.wp,← s.rect]
  exact (finProdFinEquiv i).isLt⟩

lemma group_width (j : Fin s.m) :
    (univ.filter fun i => s.group i = j).card ≤ s.w := by
  let S := univ.filter fun i => s.group i = j
  let f : S → Fin s.w := fun i => ⟨s.key i.val % s.w,Nat.mod_lt _ s.wp⟩
  have hi : Function.Injective f := by
    intro i i' he
    have h1 : s.key i.val / s.w = s.key i'.val / s.w := congrArg (fun z : Fin s.m => z.val)
      ((mem_filter.mp i.property).2.trans (mem_filter.mp i'.property).2.symm)
    have h2 : s.key i.val % s.w = s.key i'.val % s.w := congrArg Fin.val he
    apply Subtype.ext
    apply s.key_inj
    exact (Nat.mod_add_div _ s.w).symm.trans (by rw [h1,h2,Nat.mod_add_div])
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hi

def lists (y : s.Names) := routes s.t s.base s.key s.group y

def axis (u : s.Tags) (x : Fin s.r → Bool) (a : Fin 4 × Fin s.q) :=
  truncate 9 (binTotal u x a)

def report (H : s.Header) (x : s.Pos → Bool) : s.Values :=
  ((fun i => s.axis H.1 (fun j => x (i,j)),fun j => s.axis H.1 (fun i => x (i,j))),
    fun l a => truncate s.v (matrixTotal H.2.2 (x ∘ s.lists H.2.1 l) a))

def cost : ℕ := 2*s.r*(4*s.q*9) + s.l*(s.b*s.a*s.v)

def directions (H : s.Header) : Set (V s.Pos) :=
  gridD (Set.range (hashRow H.1)) (Set.range (hashRow H.1)) ∪
  {d | ∃ l a, a ∈ checks H.2.2 ∧ d = extend (s.lists H.2.1 l) a}

def full_reading (H : s.Header)
    (cap : ∀ a l, (univ.filter fun i => H.1 i a = l).card ≤ 256)
    (wide : s.t*(2*s.k)*(2*s.t^100)^4 < 2^s.v) :=
  (hash_reading H.1 cap).square.both (s.lists H.2.1) (fun _ => matrix_reading H.2.2 wide)

theorem agree (H : s.Header)
    (cap : ∀ a l, (univ.filter fun i => H.1 i a = l).card ≤ 256)
    (wide : s.t*(2*s.k)*(2*s.t^100)^4 < 2^s.v)
    (x y : s.Pos → Bool) (he : s.report H x = s.report H y) :
    ∀ d ∈ s.directions H, form (word x) d = form (word y) d :=
  (s.full_reading H cap wide).agrees x y he

lemma value_card : Fintype.card s.Values = 2^s.cost := by
  simp only [Values,Sums,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,cost]
  simp only [← pow_mul,← pow_add]
  congr 1
  ring

/-- Checkable inequalities sufficient for one finite instance. -/
structure Bounds (g ell u p e h c K : ℕ) : Prop where
  ppos : 0 < p
  lpos : 0 < s.l
  aux : 0 < K
  sep1 : e ≤ p
  sep2 : 256*s.r*e ≤ p^2
  bins : p+s.r/256 ≤ s.q
  dpos : 0 < s.d
  cpos : 0 < c
  mean : 2*(s.m*s.d) ≤ s.l*c
  var : 16*(s.m*s.d) ≤ c^2
  hpos : 0 < h
  hle : h ≤ s.m
  trace : 8 * ((s.m*K*(3*s.k*2)+1)^(s.l*(3*s.k*(3*s.k))) * 2^s.m) ≤ K^h
  mass : 2*h*s.w ≤ e*e
  rate : 2*(s.m*K)*(3*s.k) ≤ h*2^s.d
  fit : c*s.w ≤ s.t
  tmin : 17 ≤ s.t
  kpos : 0 < s.k
  kle : s.k ≤ s.t
  blocks : 4*s.t ≤ s.b*s.k
  rows : s.b*s.a ≤ s.t
  gpos : 0 < g
  gates : 128*g ≤ s.b*s.a
  sparse : 128*ell*s.t ≤ s.b*s.a*s.k
  wide : s.t*(2*s.k)*(2*s.t^100)^4 < 2^s.v
  bits : s.cost+(u+3*s.k) ≤ s.r*s.r
  epos : 0 < ell
  budget : ell*(3*s.k) ≤ g

end Layout
end
end Astra
