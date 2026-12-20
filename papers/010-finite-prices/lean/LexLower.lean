import LexCount
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I P J D U : Type} [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Nonempty I]
  {ell R h k g c p r H d : ℕ} {F : Finset (V J)}

private lemma extract {C : Type} (f : (I → Bool) → C) (z : C) (x) (hx : x ∈ univ.filter (fun a => f a = z)) : f x = z := (mem_filter.mp hx).2

theorem FiberMap.lower (A : Data I P D H)
    (b : FiberMap I J U (P → Bool) F A.report)
    (far : Apart (nullspace A.rows) h)
    (rob : Robust (nullspace A.rows) g ell R h) (margin : 2 ≤ p)
    (lim : Limits (Fintype.card I) (Fintype.card P) h ell R g d r p)
    (hb : Binary F) {f : Fn J} (hs : Supports F f) {V' : Set (Fn J)}
    (circ : Signed J k V') (out : f ∈ V') : ell*p < k := by
  have cap : Fintype.card (P → Bool)*2^((d+g)+p) ≤ 2^Fintype.card I := by
    rw [report_size,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := lim.space; omega)
  obtain ⟨z,hz⟩ := big_fiber A.report cap
  let G := pinned F b.q (b.bits z)
  let E := project b.ix G
  have size : 2^(d+g+p) ≤ E.card := by
    refine hz.trans (card_le_card_of_injOn word ?_ word_inj.injOn)
    intro x hx
    have hh := (b.hit x _).mpr ⟨x,rfl,rfl⟩
    rw [(extract A.report z _ hx)] at hh
    exact hh
  obtain ⟨v,hv⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le size)
  obtain ⟨w,hw,_⟩ := mem_image.mp hv
  have face := pin_face hb (show G.Nonempty from ⟨w,hw⟩)
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le hz)
  have he (v) (hv : v ∈ E) (j) : form v (A.rows j) = form (word y) (A.rows j) := by
    have hx : v ∈ project b.ix (pinned F b.q (b.bits (A.report y))) := by
      rw [(extract A.report z _ hy)]; exact hv
    obtain ⟨u,hu,rfl⟩ := (b.hit y _).mp hx
    exact A.agrees _ _ hu j
  have flat (j) : Flat E (A.rows j) :=
    fun a ha b hb => (he a ha j).trans (he b hb j).symm
  obtain ⟨S,⟨l,hl,len⟩,ok⟩ := circ.compile
  obtain ⟨a,ha,hr⟩ := ok f out
  have hn : Network l a := ⟨_,hl,ha⟩
  obtain ⟨m,u,hu,su,sz⟩ := hn.restrict (hr.support hs) face
  have ht := Lex.cost A.rows far rob margin lim flat (hb.projected face.sub b.ix)
    (su.projected b.ix) size (hu.project b.ix)
  rw [List.length_map] at ht
  omega
#print axioms FiberMap.lower
end
end Astra.Finite
