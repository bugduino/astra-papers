import Table
import Packet
namespace Astra.Layout
noncomputable section
open Classical Finset
variable {s : Layout} {L N : ℕ}

def headerLength (s : Layout) (L : ℕ) :=
  s.r*(4*(6*L)) + (s.m*(s.d*(3*L)) +
    ((s.b*(2*s.k)+s.t)*(512*L) + ((s.b*(2*s.k)+s.t)*(512*L) +
    (2*s.k*(s.b*s.a))*(512*L))))
def valueLength (s : Layout) :=
  (s.r*(4*s.q*9) + s.r*(4*s.q*9)) + s.l*(s.b*s.a*s.v)
def length (s : Layout) (L : ℕ) := s.r*s.r + (s.headerLength L + s.valueLength)

structure Fits (s : Layout) (L : ℕ) : Prop where
  qpos : 0 < s.q
  qfit : s.q ≤ 2^(6*L)
  lpos : 0 < s.l
  lfit : s.l ≤ 2^(3*L)
  tpos : 0 < s.t
  tfit : 2*s.t^100 ≤ 2^(512*L)

def headPacket (f : s.Fits L) : Packet s.Header (s.headerLength L) :=
  let labels := ((Packet.field f.qpos f.qfit).many 4).many s.r
  let names := ((Packet.field f.lpos f.lfit).many s.d).many s.m
  let line := (Packet.field (m:=2*s.t^100) (by have := f.tpos; positivity) f.tfit).many
    (s.b*(2*s.k)+s.t)
  let mix := (Packet.field (m:=s.t^100) (by have := f.tpos; positivity)
    (n:=512*L) (by have := f.tfit; omega)).array
    ((Equiv.prodCongr (Equiv.refl (Fin (2*s.k))) finProdFinEquiv).trans finProdFinEquiv :
      (Fin (2*s.k) × Fin s.b × Fin s.a) ≃ Fin (2*s.k*(s.b*s.a)))
  labels.pair (names.pair (line.pair (line.pair mix)))

def valuePacket (s : Layout) : Packet s.Values s.valueLength :=
  let sums := ((Packet.fixed 9).array (finProdFinEquiv : Fin 4 × Fin s.q ≃ _)).many s.r
  let matrices := ((Packet.fixed s.v).array (finProdFinEquiv : Fin s.b × Fin s.a ≃ _)).many s.l
  (sums.pair sums).pair matrices

abbrev fields (s : Layout) (L : ℕ) := Fin (s.headerLength L+s.valueLength)

def packet (f : s.Fits L) := (headPacket f).pair s.valuePacket

def order (s : Layout) (L : ℕ) (h : s.length L ≤ N) :
    ((s.Pos ⊕ s.fields L) ⊕ Fin (N-s.length L)) ≃ Fin N :=
  let e : (s.Pos ⊕ s.fields L) ≃ Fin (s.length L) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.add_sub_of_le h))

def tableIx (h : s.length L ≤ N) (i : s.Pos) := s.order L h (.inl (.inl i))
def fieldIx (h : s.length L ≤ N) (i : s.fields L) := s.order L h (.inl (.inr i))
def tailIx (h : s.length L ≤ N) (i : Fin (N-s.length L)) := s.order L h (.inr i)

def place (h : s.length L ≤ N) (x : s.Pos → Bool) (b : s.fields L → Bool)
    (a : Bits (N-s.length L)) : Bits N :=
  Sum.elim (Sum.elim x b) a ∘ (s.order L h).symm

lemma parts (h : s.length L ≤ N) (x : s.Pos → Bool) (b : s.fields L → Bool)
    (a : Bits (N-s.length L)) :
    place h x b a ∘ tableIx h = x ∧ place h x b a ∘ fieldIx h = b ∧
    place h x b a ∘ tailIx h = a := by
  simp [place,tableIx,fieldIx,tailIx,Function.comp_def]

/-- The extra field may impose any independent decision condition.
All checks use only the decoded fields, never a rank or distance test. -/
def accepts (f : s.Fits L) (h : s.length L ≤ N) (side : Bits (N-s.length L) → Prop)
    (z : Bits N) : Prop :=
  let x := z ∘ tableIx h
  let b := z ∘ fieldIx h
  let H := ((packet f).get b).1
  b = (packet f).put (H,s.report H x) ∧ side (z ∘ tailIx h)

def language (f : s.Fits L) (h : s.length L ≤ N) (side : Bits (N-s.length L) → Prop) :
    Finset (V (Fin N)) := (univ.filter (accepts f h side)).image word

lemma mem_language (f : s.Fits L) (h : s.length L ≤ N) (side : Bits (N-s.length L) → Prop)
    (z : V (Fin N)) : z ∈ language f h side ↔ ∃ x, accepts f h side x ∧ word x = z := by
  simp [language]

lemma language_binary (f : s.Fits L) (h : s.length L ≤ N) (side : Bits (N-s.length L) → Prop) :
    Binary (language f h side) := by
  intro z hz i
  obtain ⟨x,_,rfl⟩ := (mem_language _ _ _ _).mp hz
  simp [word]

theorem presents_language (f : s.Fits L) (h : s.length L ≤ N)
    (side : Bits (N-s.length L) → Prop) (ok : ∃ a, side a) :
    s.Presents (language f h side) (tableIx h) (fieldIx h) := by
  intro H v
  let b := (packet f).put (H,v)
  have he : (packet f).get b = (H,v) := (packet f).law _
  refine ⟨b,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hc,hb⟩ := mem_filter.mp hw
    obtain ⟨x,hx,rfl⟩ := (mem_language _ _ _ _).mp hc
    have hh : x ∘ fieldIx h = b := word_inj hb
    have hy := hx.1
    rw [hh,he] at hy
    have hv := (packet f).injective hy
    exact ⟨x ∘ tableIx h,(congrArg Prod.snd hv).symm,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := ok
    obtain ⟨ht,hb,hs⟩ := parts h x b a
    refine mem_image.mpr ⟨word (place h x b a),mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · refine (mem_language _ _ _ _).mpr ⟨_,?_,rfl⟩
      unfold accepts
      dsimp only
      rw [ht,hb,hs,he,hx]
      exact ⟨rfl,ha⟩
    · exact congrArg word hb
    · exact congrArg word ht

#print axioms presents_language
end
end Astra.Layout
