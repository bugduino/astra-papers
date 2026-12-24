import HalfGraph
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A B V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {r : ℕ}

def contractAux {I : Type} (x : I × B → ℂ) (z : B → ℂ) (i : I) := ∑ b, x (i,b) * z b

def AuxCap (r : ℕ) (x : (R → A) × B → ℂ) (p : ℝ) :=
  ∀ z : B → ℂ, PartialCap r (contractAux x z) (p * mass (contractAux x z))

omit [DecidableEq A] in
theorem AuxCap.bucket {x : (R → A) × B → ℂ} {p : ℝ} (h : AuxCap r x p)
    {C Ω : Type} [DecidableEq C] [Fintype Ω] (P : FlatProbe B Ω) (c : B → C)
    (k : C) (ω : Ω) :
    PartialCap r (pool P c x k ω) (p * mass (pool P c x k ω)) := by
  let z b := if c b = k then P.col b ω else 0
  have E : pool P c x k ω = contractAux x z := by
    funext a
    apply sum_congr rfl
    intro b _
    by_cases H : c b = k <;> simp [sectionBy,H,z]
  rw [E]
  exact h z

theorem one_level (sz : Fintype.card R = 2*r) (u : V → R → A) (lab : V → B)
    (unique : ∀ i j, share r u i j → lab i = lab j → i=j)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (a : ℝ)
    (H : marginal r u (fun _ => a) m)
    (x : (R → A) × B → ℂ) (cap : AuxCap r x p) :
    (∑ i, a * ‖x (u i, lab i)‖)^2 ≤
      64 * (Fintype.card (Finset R) : ℝ) * m * p * mass x := by
  by_cases hv : Nonempty V
  · let d (i : V) := (univ.filter (share r u i)).card
    obtain ⟨i,_,top⟩ := exists_max_image univ d univ_nonempty
    have H' : (d i : ℝ) * a^2 ≤ (Fintype.card (Finset R) : ℝ) * m := by
      simpa only [d,sum_const,nsmul_eq_mul] using share_bound r u _ hm H i
    have pos : 0 < d i := by
      obtain ⟨S,_,hs⟩ := exists_subset_card_eq
        (s := (univ : Finset R)) (n := r) (by rw [card_univ,sz]; omega)
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,S,hs,rfl⟩⟩
    let C := Fin (d i)
    letI : Nonempty C := ⟨⟨0,pos⟩⟩
    have deg (j : V) : (neighbours (share r u) j).card ≤ Fintype.card C := by
      rw [Fintype.card_fin]
      apply le_trans _ (top j (mem_univ j))
      exact card_le_card (fun k hk =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.2⟩)
    have E := pool_graph (FlatProbe.allPhases B) x u lab (share r u) (share_symm r u)
      (fun f : B → C => f) (colors_avg lab _ unique deg)
      (fun f k ω T good => (cap.bucket _ f k ω).indexed sz u T good)
    rw [Fintype.card_fin] at E
    rw [← mul_sum,mul_pow]
    apply (mul_le_mul_of_nonneg_left E (sq_nonneg _)).trans
    have F := mul_le_mul_of_nonneg_right H'
      (mul_nonneg (show 0 ≤ 64*p by positivity) (mass_nn x))
    exact le_trans (le_of_eq (by ring)) (F.trans (le_of_eq (by ring)))
  · letI := not_nonempty_iff.mp hv
    have mx := mass_nn x
    rw [sum_of_isEmpty]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity

end Candidate
