import SparseChannel

/-! Extract a small forced set from a rare event. Instead of partitioning
the event into many pieces, maximize the probability of the event under
planting with a penalty for the number of forced positions. Applied to
the event of low posterior mean this gives exactly the core needed in
the proof, with one maximization and no discarded mass. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]
  {p t r N δ τ σ W : ℝ} {u : ℕ}

def planted (p : ℝ) (H : Finset V → ℝ) (T : Finset V) :=
  ∑ x, Frag.ber p x * H (x ∪ T)

theorem planting (hp : 0 < p) (h1 : p < 1) (hd : p ≤ δ)
    (_ht : 0 < τ) (hs : (p/δ)^u < τ)
    (H : Finset V → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hh : τ ≤ ∑ x, Frag.ber p x * H x) :
    ∃ T : Finset V, T.card < u ∧ τ ≤ planted p H T ∧
      ∀ i, p * planted p H (insert i T) ≤ δ * planted p H T := by
  let a := p/δ
  have hd' := hp.trans_le hd
  have ha : 0 < a := div_pos hp hd'
  have ha' : a ≤ 1 := (div_le_one hd').mpr hd
  let F (T : Finset V) := planted p H T * a^T.card
  obtain ⟨T,_,hT⟩ := exists_max_image univ F univ_nonempty
  have hmass : τ ≤ F T := by
    refine le_trans ?_ (hT ∅ (mem_univ _))
    simpa [F,planted] using hh
  have hn : 0 ≤ planted p H T :=
    sum_nonneg fun x _ => mul_nonneg (ber_pos hp h1 _).le (hH _).1
  have hle : planted p H T ≤ 1 := by
    rw [← Frag.ber_sum p V]
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (ber_pos hp h1 _).le (hH _).2
  refine ⟨T,?_,hmass.trans (mul_le_of_le_one_right hn (pow_le_one₀ ha.le ha')),?_⟩
  · by_contra! h
    exact (not_le_of_gt hs) (hmass.trans
      ((mul_le_of_le_one_left (pow_nonneg ha.le _) hle).trans (pow_le_pow_of_le_one ha.le ha' h)))
  · intro i
    by_cases hi : i ∈ T
    · rw [insert_eq_of_mem hi]
      exact mul_le_mul_of_nonneg_right hd hn
    · have h := hT (insert i T) (mem_univ _)
      unfold F at h
      rw [card_insert_of_not_mem hi,pow_succ',← mul_assoc] at h
      have hh' := le_of_mul_le_mul_right h (pow_pos ha _)
      unfold a at hh'
      rw [← mul_div_assoc,div_le_iff₀ hd'] at hh'
      linarith

theorem planted_bound (hp : 0 < p) (h1 : p < 1) (hd : p ≤ δ)
    (ht : 0 < τ) (H : Finset V → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1)
    (T : Finset V) (hT : τ ≤ planted p H T)
    (h : ∀ i, p * planted p H (insert i T) ≤ δ * planted p H T) :
    ∃ P : Law (Finset V),
      (∀ x, P.mass x = Frag.ber p x * H (x ∪ T) / planted p H T) ∧
      (∀ x, P.mass x ≤ τ⁻¹ * Frag.ber p x) ∧
      ∀ i, P.E (fun x => |bit p i x|) ≤ 2*δ := by
  let m := fun x => Frag.ber p x * H (x ∪ T) / planted p H T
  have hc := ht.trans_le hT
  have hn (x) : 0 ≤ m x := div_nonneg
    (mul_nonneg (ber_pos hp h1 _).le (hH _).1) hc.le
  have hs : ∑ x, m x = 1 := by
    unfold m
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hc.ne'
  let P := Law.ofMass m hn hs
  have hm (x) : P.mass x = m x := by simp [P,Law.mass,Law.prob,Law.ofMass,mul_ite]
  refine ⟨P,hm,?_,?_⟩
  · intro x
    rw [hm,mul_comm,← div_eq_mul_inv]
    unfold m
    refine le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right
      (ber_pos hp h1 x).le (hH _).2) hc.le) ?_
    exact div_le_div_of_nonneg_left (ber_pos hp h1 x).le ht hT
  · intro i
    have he : P.E (fun x => if i ∈ x then 1 else 0) = p * planted p H (insert i T) / planted p H T := by
      have hforce := insert_force hp i (fun x => H (x ∪ T))
      rw [P.expand]
      calc
        _ = (∑ x, Frag.ber p x * (if i ∈ x then H (x ∪ T) else 0)) / planted p H T := by
          simp only [div_eq_mul_inv, sum_mul]
          exact sum_congr rfl fun x _ => by by_cases hi : i ∈ x <;> simp [hi,hm,m,div_eq_mul_inv]
        _ = _ := by
          rw [hforce]
          simp only [planted,union_assoc,show ({i} : Finset V) ∪ T = insert i T by ext; simp]
    have hh := P.mono (f:=fun x => |bit p i x|) (g:=fun x => (if i ∈ x then 1 else 0) + p)
      (fun x => by
        by_cases hi : i ∈ x <;> simp only [bit,hi,if_true,if_false] <;> rw [abs_le] <;> constructor <;> linarith)
    rw [P.add,P.const,he] at hh
    linarith [(div_le_iff₀ hc).mpr (h i)]

structure CoreRates (p t r N δ τ σ W : ℝ) (u : ℕ) : Prop where
  hp : 0 < p
  hp1 : p < 1
  ht : 0 < t
  ht1 : t < 1
  hr : 0 < r
  hr1 : r < 1
  he : p*(1-r)+r = t
  hN : 1 ≤ N
  hd : p ≤ δ
  hτ : 0 < τ
  hτ1 : τ ≤ 1
  hsize : (p/δ)^u < τ
  hW : 1 ≤ W
  hwt : weight t ≤ W
  hwp : W*p ≤ 1
  hσ : 0 < σ
  error : smoothing u N τ⁻¹ (2*δ) W p ≤ σ^2

theorem core (h : CoreRates p t r N δ τ σ W u) (hn : Fintype.card V ≤ N)
    (G H : Finset V → ℝ) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hh : τ ≤ ∑ x, Frag.ber p x * H x)
    (he : ∀ x, H x ≠ 0 → (∑ w, Frag.ber r w * G (w ∪ x)) ≤ σ) :
    ∃ T : Finset V, T.card < u ∧ (∑ w, Frag.ber t w * G (w ∪ T)) ≤ 2*σ := by
  obtain ⟨T,ht,hT,h'⟩ := planting h.hp h.hp1 h.hd h.hτ h.hsize H hH hh
  obtain ⟨P,hm,hcap,hmarg⟩ := planted_bound h.hp h.hp1 h.hd h.hτ H hH T hT h'
  have hc : 1 ≤ τ⁻¹ := (one_le_inv₀ h.hτ).mpr h.hτ1
  have hd : 0 < 2*δ := mul_pos (by norm_num) (h.hp.trans_le h.hd)
  have hs := smooth_test P h.hp h.hp1 h.ht h.ht1 h.hr h.hr1 h.he h.hN hn hc hcap
    hd hmarg u h.hW h.hwt h.hwp (fun x => G (x ∪ T)) (fun _ => hG _)
  have hmean : (∑ x, P.mass x * ∑ w, Frag.ber r w * G ((w ∪ x) ∪ T)) ≤ σ := by
    calc
      _ ≤ ∑ x, P.mass x * σ := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : H (x ∪ T) = 0
        · simp [hm,hx]
        · simp only [union_assoc]
          exact mul_le_mul_of_nonneg_left (he _ hx) (P.mass_nn _)
      _ = _ := by rw [← sum_mul,P.mass_sum,one_mul]
  have hpos := h.hσ
  exact ⟨T,ht,by nlinarith [hs.trans h.error]⟩

end Sparse
