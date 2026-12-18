import Flagged
namespace Astra.CNF
noncomputable section
open Classical Finset
variable {M n c L : ℕ}

lemma width_pow (x : ℕ) : (x+1)^2 ≤ 4 * 2^x := by
  induction x with
  | zero => norm_num
  | succ x ih =>
    by_cases h : x < 2
    · interval_cases x <;> norm_num
    rw [pow_succ 2 x]
    nlinarith

lemma width_sq (x : ℕ) : width x ^ 2 ≤ 4*x := by
  by_cases hx : x = 0
  · simp [hx,width]
  rw [width,if_neg hx]
  exact (width_pow _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hx))

theorem enough (h : 1024*(c+1)^2 ≤ L) : need L c ≤ L := by
  let w := 1 + width L + width (4*L)
  have he : w^2 ≤ 64*L := by
    have h1 := width_sq L
    have h2 := width_sq (4*L)
    have h3 : 1 ≤ L := (show 0 < 1024*(c+1)^2 by positivity).trans_le h
    have hd : ∀ a b : ℕ, (1+a+b)^2 ≤ 3*(1+a^2+b^2) := by
      intro a b
      have hh : (1+(a:ℤ)+b)^2 ≤ 3*(1+(a:ℤ)^2+(b:ℤ)^2) := by
        nlinarith [sq_nonneg ((a:ℤ)-1), sq_nonneg ((b:ℤ)-1), sq_nonneg ((a:ℤ)-b)]
      exact_mod_cast hh
    unfold w
    exact (hd _ _).trans (by omega)
  have hc : need L c ≤ 4*(c+1)*w := by unfold need front stride w; nlinarith
  refine hc.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  exact (Nat.mul_le_mul_left _ he).trans (by nlinarith [Nat.mul_le_mul_right L h])

def room (M : ℕ) := (M-1)/5
lemma fits (h : 0 < M) : 5*room M+1 ≤ M := by unfold room; omega

def side (M : ℕ) (x : Bits M) : Prop :=
  if h : 0 < M then flagTest (fits h) x else x = (fun _ => false)

theorem side_ok (M : ℕ) : ∃ x, side M x := by
  refine ⟨fun _ => false,?_⟩
  rw [side]
  split
  · exact Or.inl rfl
  · rfl

def PinSat {B : Type} (F : Finset (V (Fin M))) (f : B → Fin M) (b : B → Bool) :=
  ∃ x ∈ F, x ∘ f = word b

lemma side_reduction (hm : 0 < M) (F : Formula n c) (hn : n ≤ 4*room M)
    (hc : need (room M) c ≤ room M) :
    (∃ z, side M z ∧ z ∘ pins (fits hm) = lock (encode F hn hc)) ↔
      ∃ x, Satisfies F x := by
  constructor
  · rintro ⟨z,hz,hb⟩
    rw [side,dif_pos hm] at hz
    exact ⟨_,(parse_encode F hn hc _).mp ((flag_locked _ _ _ hb).mp hz).2⟩
  · rintro ⟨x,hx⟩
    obtain ⟨hb,ha,ht⟩ := filled (fits hm) (encode F hn hc) (pad hn x)
    refine ⟨_,?_,hb⟩
    rw [side,dif_pos hm,flag_locked _ _ _ hb,ha,parse_encode,pad_spec]
    exact ⟨ht,hx⟩

#print axioms side_reduction
end
end Astra.CNF
