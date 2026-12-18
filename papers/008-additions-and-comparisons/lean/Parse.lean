import Packet
import Mathlib.Data.Nat.Log
namespace Astra.CNF
noncomputable section
open Classical Finset
variable {n m c L w : ℕ}

abbrev Lit (n : ℕ) := Bool × Fin n
abbrev Formula (n c : ℕ) := Fin c → Fin 3 → Lit n
def Satisfies (F : Formula n c) (x : Bits n) : Prop :=
  ∀ i, ∃ j, x (F i j).2 ≠ (F i j).1

def digit : Packet Bool 1 where
  put x := fun _ => x
  get x := x 0
  law _ := rfl

def msb (w : ℕ) : Packet (Fin (2^w)) w where
  put x := (Packet.fixed w).put x ∘ Fin.rev
  get x := (Packet.fixed w).get (x ∘ Fin.rev)
  law x := by simpa [Function.comp_def] using (Packet.fixed w).law x

def width (n : ℕ) := if n = 0 then 0 else Nat.log 2 n + 1
lemma width_ok (n : ℕ) : n < 2^width n := by
  by_cases h : n = 0
  · simp [width,h]
  · simpa [width,h] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

def front (L : ℕ) := width L + width L
def stride (L : ℕ) := 3 * (1 + width (4*L))
def need (L c : ℕ) := front L + c * stride L
def header (L : ℕ) := (msb (width L)).pair (msb (width L))
def clauses (L c : ℕ) := (((digit.pair (msb (width (4*L)))).many 3).many c)

def window (x : Bits L) (off w : ℕ) : Bits w := fun i =>
  if h : off + i.val < L then x ⟨_,h⟩ else false

def body (z : Fin c → Fin 3 → Bool × Fin (2^width n)) (x : Bits n) : Prop :=
  (∀ i j, 1 ≤ (z i j).2.val ∧ (z i j).2.val ≤ n) ∧
  ∀ i, ∃ j, ∃ k : Fin n, k.val+1 = (z i j).2.val ∧ x k ≠ (z i j).1

def parse (q : Bits L) (x : Bits (4*L)) : Prop :=
  let v := (header L).get (window q 0 (front L))
  let a := front L + v.1.val
  a + v.2.val * stride L ≤ L ∧
  body ((clauses L v.2.val).get (window q a (v.2.val * stride L))) x

def join (L : ℕ) (u : Bits n) (v : Bits m) : Bits L := fun i =>
  if h : i.val < n then u ⟨_,h⟩ else
    if h : i.val-n < m then v ⟨_,h⟩ else false

lemma windows (u : Bits n) (v : Bits m) (h : n+m ≤ L) :
    window (join L u v) 0 n = u ∧ window (join L u v) n m = v := by
  constructor
  · funext i
    have hi : i.val < L := by omega
    simp [window,join,hi]
  · funext i
    have hi : n + i.val < L := by omega
    simp [window,join,hi]

def digits (F : Formula n c) (h : n ≤ 4*L) :
    Fin c → Fin 3 → Bool × Fin (2^width (4*L)) :=
  fun i j => ((F i j).1,⟨(F i j).2.val+1,
    lt_of_le_of_lt (by have := (F i j).2.isLt; omega) (width_ok (4*L))⟩)

def initial (L c : ℕ) (hc : c ≤ L) : Fin (2^width L) × Fin (2^width L) :=
  (⟨0,by positivity⟩,⟨c,hc.trans_lt (width_ok L)⟩)

lemma clauses_fit (h : need L c ≤ L) : c ≤ L := by
  have he : c ≤ c*stride L := Nat.le_mul_of_pos_right _ (by unfold stride; positivity)
  unfold need at h
  omega

def encode (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) : Bits L :=
  join L ((header L).put (initial L c (clauses_fit hc)))
    ((clauses L c).put (digits F hn))

lemma body_iff (F : Formula n c) (hn : n ≤ 4*L) (x : Bits (4*L)) :
    body (digits F hn) x ↔ Satisfies F (x ∘ Fin.castLE hn) := by
  constructor
  · rintro ⟨_,h⟩ i
    obtain ⟨j,k,hk,hv⟩ := h i
    have he : Fin.castLE hn (F i j).2 = k := Fin.ext
      (Nat.add_right_cancel (show k.val + 1 = (F i j).2.val + 1 from hk)).symm
    exact ⟨j,by rw [Function.comp_apply,he]; exact hv⟩
  · intro h
    constructor
    · intro i j
      simp only [digits]
      have := (F i j).2.isLt
      omega
    · intro i
      obtain ⟨j,hj⟩ := h i
      exact ⟨j,Fin.castLE hn (F i j).2,rfl,hj⟩

theorem parse_encode (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    (x : Bits (4*L)) :
    parse (encode F hn hc) x ↔ Satisfies F (x ∘ Fin.castLE hn) := by
  obtain ⟨h1,h2⟩ := windows ((header L).put (initial L c (clauses_fit hc)))
    ((clauses L c).put (digits F hn)) hc
  change window (encode F hn hc) 0 (front L) = _ at h1
  change window (encode F hn hc) (front L) (c*stride L) = _ at h2
  unfold parse
  rw [h1,(header L).law]
  change front L + 0 + c*stride L ≤ L ∧
    body ((clauses L c).get (window (encode F hn hc) (front L + 0) (c*stride L))) x ↔ _
  unfold need at hc
  rw [add_zero,h2,(clauses L c).law,and_iff_right hc,body_iff]

#print axioms parse_encode
end
end Astra.CNF
