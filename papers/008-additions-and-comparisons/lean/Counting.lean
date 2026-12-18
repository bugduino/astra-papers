import Block

namespace Astra
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {D : Set (V I)} {E : Finset (V I)}
  {l : List (Fn I)} {f : Fn I} {g ell R t : ℕ}

lemma no_hit {d : V I} (h : hits l d = 0) : ∀ u ∈ l, u d = 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [hits_cons] at h
    have hu : u d = 0 := by
      by_contra hn
      rw [if_pos hn] at h
      omega
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hu
    · exact ih (by omega) _ hv

lemma cardinal_after {a b p : ℕ} (ht : p ≤ t)
    (h : 2^(t+R) ≤ a) (hc : a ≤ 2^p*b) : 2^(t-p+R) ≤ b := by
  have hh := h.trans hc
  rw [show t+R = p+(t-p+R) by omega,pow_add] at hh
  exact Nat.le_of_mul_le_mul_left hh (by exact pow_pos (by decide) _)

lemma dense_or_sparse (l : List (Fn I)) (ell : ℕ) :
    (∃ i : I, ell ≤ hits l (axis i 1) ∧ ell ≤ hits l (axis i (-1))) ∨
    (∃ s : V I, (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i, hits l (axis i (s i)) < ell) := by
  by_cases hd : ∃ i : I, ell ≤ hits l (axis i 1) ∧ ell ≤ hits l (axis i (-1))
  · exact Or.inl hd
  right
  have he : ∀ i : I, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ hits l (axis i s) < ell := by
    intro i
    by_cases h : ell ≤ hits l (axis i 1)
    · exact ⟨-1,.inr rfl,lt_of_not_ge (fun hn => hd ⟨i,h,hn⟩)⟩
    · exact ⟨1,.inl rfl,lt_of_not_ge h⟩
  choose s hs hhit using he
  exact ⟨s,hs,hhit⟩

/-- Finite gate theorem. E has at least 2^(t+R) distinct binary points.
Every report direction has constant score there. The bound counts gates
in the original chronological list including any repeated computations. -/
theorem gate_bound (ho : Obstruction D g ell R) (he : 0 < ell) (hr : 0 < R)
    (hbudget : ell*R ≤ g) (hm : Network l f) (hf : Supports E f)
    (hb : Binary E) (hd : ∀ d ∈ D, Flat E d) (hc : 2^(t+R) ≤ E.card) :
    ell*t ≤ l.length := by
  suffices ∀ n : ℕ, ∀ (l : List (Fn I)) (f : Fn I) (E : Finset (V I)) (t : ℕ),
      l.length = n → Network l f → Supports E f → Binary E →
      (∀ d ∈ D, Flat E d) → 2^(t+R) ≤ E.card → ell*t ≤ l.length from
    this _ l f E t rfl hm hf hb hd hc
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l f E t hlen hm hf hb hd hc
    by_cases ht : t = 0
    · simp [ht]
    have hg : 0 < g := (Nat.mul_pos he hr).trans_le hbudget
    have step : ∀ (B : Finset (V I)) (k : List (Fn I)) (a : Fn I) (p : ℕ),
        B ⊆ E → Network k a → Supports B a → E.card ≤ 2^p * B.card →
        k.length < l.length → k.length + ell*p ≤ l.length → ell*t ≤ l.length := by
      intro B k a p hsub hk ha hcard hlt hcost
      by_cases hp : p ≤ t
      · have ind := ih _ (hlt.trans_eq hlen) k a B (t-p) rfl hk ha
          (fun y hy => hb y (hsub hy))
          (fun d hd' y hy z hz => hd d hd' y (hsub hy) z (hsub hz))
          (cardinal_after hp hc hcard)
        calc
          ell*t = ell*(t-p) + ell*p := by rw [← Nat.mul_add,Nat.sub_add_cancel hp]
          _ ≤ k.length + ell*p := Nat.add_le_add_right ind _
          _ ≤ _ := hcost
      · exact le_trans (Nat.mul_le_mul_left _ (le_of_not_ge hp))
          ((Nat.le_add_left _ _).trans hcost)
    by_cases hz : ∀ d ∈ D, hits l d = 0
    case neg =>
      push_neg at hz
      obtain ⟨d,hD,hh⟩ := hz
      obtain ⟨k,a,hk,ha,hk'⟩ := hm.restrict hf ((hd d hD).self hf.ne)
      exact step E k a 0 Subset.rfl hk ha (by simp) (by omega) (by simp; omega)
    let b := l.take g
    let k := l.drop g
    have hk : b ++ k = l := List.take_append_drop _ _
    have hb' : b.length = min g l.length := List.length_take
    rcases dense_or_sparse b ell with ⟨i,hp,hn⟩ | ⟨s,hs,hh⟩
    · obtain ⟨B,r,hsign,hface,hsize,_⟩ := majority hb hf.ne i
      have hh : ell ≤ hits l (axis i r) := by
        rw [← hk,hits_append]
        exact le_trans (by rcases hsign with rfl|rfl; exact hp; exact hn) (Nat.le_add_right _ _)
      obtain ⟨k',a,hk',ha,hlen'⟩ := hm.restrict hf hface
      exact step B k' a 1 hface.sub hk' ha (by simpa using hsize) (by omega) (by simp; omega)
    · obtain ⟨T,hl,hrd⟩ := hm
      rw [← hk] at hl
      obtain ⟨S,hbRun,hkRun⟩ := hl.cut
      have hvan : ∀ u ∈ b, ∀ d ∈ D, u d = 0 := by
        intro u hu d hD
        apply no_hit (hz d hD) u
        rw [← hk]
        exact List.mem_append_left _ hu
      obtain ⟨U,J,hU,hJ,hjr⟩ := low_rank hbRun ho (by omega) hs hh hvan
      have hsplit : Split U b k f := ⟨S,T,hU,hkRun,hrd⟩
      obtain ⟨B,k',a,hsub,hk',ha,hcard,hsize⟩ := clear_block hsplit hf hb hJ
      have hklen : k.length = l.length - g := List.length_drop
      by_cases hlong : g ≤ l.length
      · have pay := (Nat.mul_le_mul_left ell hjr.le).trans hbudget
        exact step B k' a J.card hsub hk' ha hcard (by omega) (by omega)
      · have hk0 : k' = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hk0] at hk'
        have hsmall := no_gates hk' ha
        have hbig := hc.trans (hcard.trans (Nat.mul_le_mul_left _ hsmall))
        rw [mul_one] at hbig
        exact False.elim (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
          (show J.card < t+R by omega)) hbig)

#print axioms gate_bound
end
end Astra
