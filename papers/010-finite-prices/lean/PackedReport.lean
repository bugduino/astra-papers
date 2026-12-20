import PackedCost
namespace Astra.Finite.Packed
noncomputable section
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096
open Classical Finset Bank Cert
variable {i C l : ℕ}

instance inhabitedI (i) : Nonempty (I i) := ⟨⟨0,mp i⟩⟩
lemma live (hi : 2^100 ≤ i) : Nonempty (X i) := by
  have ht := (scale hi).scale
  haveI : Nonempty (Fin (U i^100)) := ⟨⟨0,pow_pos (by omega) _⟩⟩
  apply Fintype.card_pos_iff.mp
  rw [Fintype.card_prod,Moment.prefix_count]
  exact Nat.mul_pos (Nat.two_pow_pos _) Fintype.card_pos

structure Setup (i : ℕ) where
  big : 2^100 ≤ i
  order : Fixed.Bits (ix i) ≃ I i
  packed : Ternary.Packing (Q i) (K i) (A i) (2*j i)
  routes : Plans (M i) (Q i) (U i) (D i) (L i)
  valid : Valid (E i) routes
  c : Astra.Line (K i) (U i) (F i)
  f : Astra.Line (K i) (U i) (F i)
  lines : Lines c f

theorem available (hi : 2^100 ≤ i) : Nonempty (Setup i) := by
  obtain ⟨⟨p,hp⟩,c,f,hf⟩ := (scale hi).parts
  obtain ⟨pack⟩ := packing hi
  have he : Fintype.card (Fixed.Bits (ix i)) = M i := Fixed.whole _
  exact ⟨hi,Fintype.equivFinOfCardEq he,pack,p,hp,c,f,hf⟩

variable (s : Setup i)
def Setup.data : X i → Data (I i) (P i) (Rows i) (bound i) :=
  (scale s.big).panel (Fixed.relabeled s.order) (Fixed.re_cap s.order) s.routes s.c s.f
    (Ternary.tap s.packed)
lemma Setup.exceptions :
    Rate (fun x => let W := nullspace (s.data x).rows
      ¬(Apart W (H i) ∧ Robust W (G i) (n i) (R i) (H i))) (2/2^rare i) := by
  have hh := (scale s.big).exceptions (Fixed.relabeled s.order) (Fixed.re_cap s.order)
    (Fixed.re_peel s.order) s.valid s.lines (Ternary.tap s.packed) (Ternary.tap_inj _)
  exact hh.reindex

def Setup.batch (x : X i) : Ternary.Batch (Q i) (K i) (U i) (F i) (A i) (2*j i) :=
  ⟨s.packed,s.c,s.f,x.2⟩
lemma caps (hi : 2^100 ≤ i) (hc : multiplier 256 ≤ (2:ℤ)^C) :
    U i ≤ 256^(200*i) ∧ F i*(2*K i) ≤ 256^(200*i) ∧
    multiplier 256 ^ (200*i) * 2^w i ≤ (2:ℤ)^W C i := by
  refine ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))).trans (radix hi),?_,?_⟩
  · refine le_trans ?_ (radix hi)
    unfold F K; exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (multiplier_pos _).le hc (200*i))
      (by positivity : 0 ≤ (2:ℤ)^w i)).trans ?_
    rw [← pow_mul,← pow_add]
    unfold W w
    exact le_of_eq (by congr 1; ring)

abbrev Map (s : Setup i) (l : ℕ) (x : X i) := FiberMap (I i) (Fin (5*l+1))
  (CNF.Fix l) (P i → Bool) (CNF.flagged l) (s.data x).report

lemma Setup.faces (hc : multiplier 256 ≤ (2:ℤ)^C) (hp : 0 < l)
    (hn : M i + 3*total C i ≤ 4*l) (hl : CNF.need l (total C i) ≤ l) (x : X i) :
    Nonempty (Map s l x) := by
  obtain ⟨ht,hb,hw⟩ := caps s.big hc
  exact bank_transfer (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1) (s.batch x)
    ht hb (scale s.big).wide hw hp (by rw [Fintype.card_fin]; exact hn) hl

#print axioms Setup.faces
#print axioms Setup.exceptions
end
end Astra.Finite.Packed
