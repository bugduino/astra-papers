import CubeSpace
namespace Astra.Finite.Cubic
noncomputable section
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
open Classical Finset
variable {i N B : ℕ}

instance inhabitedI (i) : Nonempty (I i) := ⟨⟨0,mp i⟩⟩
instance inhabitedX (i) : Nonempty (X i) := by
  have ht := (scale i).scale
  haveI : Nonempty (Fin (t i^100)) := ⟨⟨0,pow_pos (by omega) _⟩⟩
  apply Fintype.card_pos_iff.mp
  rw [Fintype.card_prod,Moment.prefix_count]
  exact Nat.mul_pos (Nat.two_pow_pos _) Fintype.card_pos

structure Setup (i : ℕ) where
  tag : X i ↪ (U i → Bool)
  order : Fixed.Bits i ≃ I i
  routes : Plans (M i) (q i) (t i) (d i) (L i)
  valid : Valid (e i) routes
  c : Astra.Line (v i) (t i) (b i)
  f : Astra.Line (v i) (t i) (b i)
  lines : Lines c f

theorem available (i) : Nonempty (Setup i) := by
  obtain ⟨⟨p,hp⟩,c,f,hf⟩ := (scale i).parts
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le (α:=X i) (β:=U i → Bool)
    (by rw [report_size,Fintype.card_fin]; exact header i)
  have he : Fintype.card (Fixed.Bits i) = M i := (Fixed.whole i).trans (card i)
  exact ⟨tag,Fintype.equivFinOfCardEq he,p,hp,c,f,hf⟩

variable (s : Setup i) (space : 4096*M i ≤ N)

def Setup.data : X i → Data (I i) (P i) (D i) (H i) :=
  (scale i).panel (Fixed.relabeled s.order) (Fixed.re_cap s.order) s.routes s.c s.f
    (a:=a i) (fun _ => id)

def extra (space : 4096*M i ≤ N) : (T i N → Bool) → Prop :=
  CNF.flagTest (L:=M i) (by simpa only [T,Fintype.card_fin] using (full space).2)

def Setup.family (space : 4096*M i ≤ N) : Finset (V (J i N)) := tagged s.data s.tag (extra space)

def Setup.ports (space : 4096*M i ≤ N) (x : X i) :
    FiberMap (I i) (J i N) (U i ⊕ P i) (P i → Bool) (s.family space) (s.data x).report :=
  port s.data s.tag (extra space) (Or.inl rfl) x

def Setup.price (space : 4096*M i ≤ N) (B : ℕ) := runPrice s.data (s.ports space) B (steps i)
lemma Setup.exceptions :
    Rate (fun x => let W := nullspace (s.data x).rows
      ¬(Apart W (Fixed.dist i) ∧ Robust W (g i) (E i) (R i) (Fixed.dist i))) (2/2^r i) := by
  have hh := (scale i).exceptions (Fixed.relabeled s.order) (Fixed.re_cap s.order)
    (Fixed.re_peel s.order) s.valid s.lines (fun _ => id) (fun _ => Function.injective_id)
  exact hh.reindex

theorem Setup.result (space : 4096*M i ≤ N) (size : N ≤ B) :
    Guarantee (s.family space) (s.price space B) B (steps i) (r i) (E i*r i) (r i) := by
  have hl := (full space).1
  have ht : M i ≤ Fintype.card (J i N) := by omega
  have bd : H i ≤ (2^Fintype.card (J i N))^402 := by
    refine le_trans ?_ (Nat.le_self_pow (by decide) _)
    exact max_le (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) ((room i).1.trans ht))
  have hs := rows i
  have hh := public_test (F:=s.family space) s.data (s.ports space) (tagged_binary s.data s.tag (extra space)) (limits i) s.exceptions
    (by omega) bd (hl.le.trans size)
  exact hh.reindex

#print axioms Setup.result
end
end Astra.Finite.Cubic
