import Layout
namespace Astra.Layout
noncomputable section
open Classical Finset
variable {s : Layout} {g ell u p e h c K : ℕ}

theorem Bounds.good (b : s.Bounds g ell u p e h c K) :
    ∃ H : s.Header, Obstruction (s.directions H) g ell (3*s.k) ∧
      ∀ x y, s.report H x = s.report H y →
        ∀ d ∈ s.directions H, form (word x) d = form (word y) d := by
  letI : NeZero p := ⟨b.ppos.ne'⟩
  letI : NeZero s.l := ⟨b.lpos.ne'⟩
  letI : NeZero K := ⟨b.aux.ne'⟩
  obtain ⟨tags,hs,hb⟩ := hash_header (d:=e) (q:=s.q) (Fin s.r) (Fin p)
    (by simpa using b.sep1) (by simpa using b.sep2) (by simpa using b.bins)
  obtain ⟨names,hn⟩ := spreading_lists (L:=Fin s.l) (h:=h) (w:=s.w) (δ:=e*e) (k:=s.k)
    (R:=3*s.k) (t:=s.t) (Fin K) s.base s.key_inj s.group
    (by intro j; convert s.group_width j using 1; congr 2) b.dpos b.cpos
    (by simpa using b.mean) (by simpa using b.var) b.hpos (by simpa using b.hle)
    (by simpa only [Fintype.card_fin,Fintype.card_prod] using b.trace)
    b.mass s.wp (by simpa using b.rate) b.fit (by have := b.kpos; omega)
  obtain ⟨z,hz⟩ := finite_matrix b.tmin b.kpos b.kle b.blocks b.rows b.gpos b.gates b.sparse
  let H : s.Header := (tags,names,z)
  have hd := hash_distance hs
  exact ⟨H,assemble (A:=fun _ => checks z) (grid_distance hd hd) hn (fun _ => hz),
    s.agree H hb b.wide⟩

variable {J B : Type} [Fintype J] [Fintype B] {F : Finset (V J)}
    {table : s.Pos → J} {pins : B → J}

def Presents (s : Layout) (F : Finset (V J)) (table : s.Pos → J) (pins : B → J) :=
  ∀ (H : s.Header) (v : s.Values), ∃ y : B → Bool, ∀ z,
    z ∈ project table (pinned F pins y) ↔ ∃ x, s.report H x = v ∧ z = word x

theorem Bounds.hard (b : s.Bounds g ell u p e h c K) (binary : Binary F)
    (present : s.Presents F table pins) :
    Nonempty (HardFace F table g ell (3*s.k) u) := by
  obtain ⟨H,ho,ha⟩ := b.good
  choose head hh using present H
  have hc : Fintype.card s.Values * 2^(u+3*s.k) ≤ 2^Fintype.card s.Pos := by
    rw [s.value_card,← pow_add,Fintype.card_prod,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) b.bits
  haveI : Nonempty s.Values := ⟨s.report H (fun _ => false)⟩
  refine report_face binary (s.report H) hc pins head
    (fun x => (hh _ _).mpr ⟨x,rfl,rfl⟩) _ ?_ ho b.epos
    (by have := b.kpos; omega) b.budget
  intro v d hd z hz z' hz'
  obtain ⟨x,hx,rfl⟩ := (hh v _).mp hz
  obtain ⟨y,hy,rfl⟩ := (hh v _).mp hz'
  exact ha x y (hx.trans hy.symm) d hd

theorem Bounds.additions (b : s.Bounds g ell u p e h c K) (binary : Binary F)
    (present : s.Presents F table pins)
    {n : ℕ} {A : Set (Fn J)} {f : Fn J} {factor : ℝ} (hc : Positive J n A)
    (hout : f ∈ A) (approximation : Approximates F factor f) : ell*u ≤ n :=
  positive_lower (b.hard binary present).some binary hc hout approximation

theorem Bounds.rectifiers (b : s.Bounds g ell u p e h c K) (binary : Binary F)
    (present : s.Presents F table pins)
    {n : ℕ} {A : Set (Fn J)} {f a : Fn J} {error : ℝ} (hc : Signed J n A)
    (hout : f ∈ A) (support : Supports F a) (approximation : ∀ x, |a x - f x| ≤ error) :
    ell*u ≤ n :=
  signed_bounded_error (b.hard binary present).some hc hout support approximation

#print axioms Bounds.additions
#print axioms Bounds.rectifiers
end
end Astra.Layout
