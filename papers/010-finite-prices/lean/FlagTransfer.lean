import Embedding
import Bridge10
namespace Astra.Finite
noncomputable section
open Classical Finset CNF Cert
variable {J I P D C Y : Type} [Fintype I] [Fintype J] [Fintype P]
    [Fintype D] [Fintype Y] [Fintype C]
    {H B d h L t : ℕ}

structure FiberMap (I J P C : Type) [Fintype I] [Fintype J] [Fintype P] (F : Finset (V J)) (r : (I → Bool) → C) where
  ix : I → J
  inj : Function.Injective ix
  q : P → J
  pins : Function.Injective q
  bits : C → P → Bool
  hit : ∀ y v, v ∈ project ix (pinned F q (bits (r y))) ↔ ∃ x, r x = r y ∧ v = word x

lemma pin_inj (L : ℕ) : Function.Injective (CNF.pins (L:=L) le_rfl) := by
  rintro (i|i) (j|j) e <;> simp [CNF.pins,Fin.ext_iff] at * <;> omega

lemma cert_transfer (r : (I → Bool) → C) (f : (I → Bool) → Y → Bool)
    (hc : Proves (Inputs I) (Signal f) t)
    (same : ∀ x y, f x = f y ↔ r x = r y)
    (hp : 0 < L)
    (hn : Fintype.card I + 3*(t + Fintype.card Y) ≤ 4*L)
    (hl : need L (t + Fintype.card Y) ≤ L)
    :
    Nonempty (FiberMap I (Fin (5*L+1)) (Fix L) C (flagged L) r) := by
  let ix := Fintype.equivFin I
  let pos := Fin.castLE (show Fintype.card I ≤ 4*L by omega) ∘ ix
  let z (c : C) := if h : ∃ x, r x = c then h.choose else fun _ => false
  have hz (x) : r (z (r x)) = r x := by
    have e : ∃ y, r y = r x := ⟨x,rfl⟩
    rw [show z (r x) = e.choose by simp [z,e]]
    exact e.choose_spec
  choose q hq using fun c => certificate_face f hc (f (z c)) hp hn hl ix pos (fun _ => rfl)
  let a := assignment (L:=L) le_rfl
  have inj : Function.Injective a := by
    intro i j e
    simpa [a,assignment,Fin.ext_iff] using e
  have pi : Function.Injective pos := by
    intro i j he
    exact ix.injective (Fin.ext (congrArg (fun i : Fin (4*L) => i.val) he))
  refine ⟨a ∘ pos,inj.comp pi,pins le_rfl,pin_inj L,fun c => lock (q c),?_⟩
  intro c v
  apply (hq (r c) v).trans
  simp only [same,hz]

def Data.place {F : Finset (V J)} (s : Data I P D H)
    (p : FiberMap I J Y (P → Bool) F s.report) (B d : ℕ) :
    Scheme I J D (P → Bool) :=
  ⟨p.ix,p.inj,s.report,s.rows,s.integer,
    lockPrice p.q p.bits (lockSize J D H (grid B) d)⟩

lemma Data.placed {F : Finset (V J)} (s : Data I P D H)
    (p : FiberMap I J Y (P → Bool) F s.report) (B d : ℕ) :
    Encoding (s.place p B d) F p.q p.bits := by
  constructor
  · intro y
    obtain ⟨v,hv,eq⟩ := mem_image.mp ((p.hit y _).mpr ⟨y,rfl,rfl⟩)
    exact ⟨v,(mem_filter.mp hv).1,eq,(mem_filter.mp hv).2⟩
  intro y u hu eq
  have m : u ∘ p.ix ∈ project p.ix (pinned F p.q (p.bits (s.report y))) :=
    mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,eq⟩,rfl⟩
  obtain ⟨z,e,hz⟩ := (p.hit y _).mp m
  intro j
  change form (u ∘ p.ix) (s.rows j) = form (word y) (s.rows j)
  rw [hz,s.agrees _ _ e]

theorem Data.transfer {F : Finset (V J)} (s : Data I P D H)
    (p : FiberMap I J Y (P → Bool) F s.report) (hb : Binary F)
    (far : Apart (nullspace s.rows) h) (size : h ≤ Fintype.card I) (steps : d ≤ B) :
    Test (s.place p B d) F B d h :=
  make_test hb (s.placed p B d) s.bound rfl far size steps

end
end Astra.Finite
