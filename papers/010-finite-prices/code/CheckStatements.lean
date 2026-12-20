import Study010

/-! A reader's version of the theorems. Count actual bit strings,
    use integer powers and test the sum of the actual products. -/
namespace Astra.Finite.Review
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
variable {J S : Type} [Fintype J] [Fintype S] {N B l : ℕ}

def hits (F : Finset (V J)) (f : Fn J) (K : ℝ) (x : J → ℤ) :=
  let X := fun j => (2:ℝ)^(x j)
  let Z := ∑ w ∈ F, ∏ i ∈ univ.filter (fun j => w j = 1), X i
  Z/K ≤ f X ∧ f X ≤ K*Z

def chance (F : Finset (V J)) (f : Fn J) (K : ℝ) (sample : S → J → ℤ) : ℝ :=
  ((univ.filter fun s => hits F f K (sample s)).card : ℝ) / Fintype.card S

lemma power (z : ℤ) : (2:ℝ)^z = Real.exp ((z:ℝ) * Real.log 2) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm]

lemma translate [Nonempty S] {F : Finset (V J)} {f : Fn J} {K p : ℝ}
    {sample : S → J → ℤ} {draw : S → V J}
    (eq : ∀ s j, (sample s j : ℝ) = draw s j)
    (bound : Rate (fun s => Success F f K (draw s)) p) :
    chance F f K sample ≤ p := by
  have he (s : S) : (fun j => (2:ℝ)^(sample s j)) = prices (draw s) :=
    funext fun j => (power _).trans (by rw [eq]; rfl)
  have he' : (fun s => hits F f K (sample s)) = (fun s => Success F f K (draw s)) := by
    funext s
    unfold hits Success partition weight
    dsimp only
    rw [he]
    simp only [prod_filter]
  rw [Rate,mul_comm] at bound
  unfold chance
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card S:ℝ))]
  rw [← ntrue_card, he']
  exact bound


theorem table (big : 4096*Cubic.M 0 ≤ N) (len : N ≤ B) :
    let i := Cubic.index N
    let fit := (Cubic.index_spec big).1
    let F := (Cubic.canonical i).family fit
    let sample := Cubic.generate fit len
    Fintype.card (Cubic.J i N) = N ∧
    N ≤ 2^336*Cubic.r i ∧ N^4 ≤ (2^660*(Nat.log 2 N)^2*(Cubic.E i*Cubic.r i))^3 ∧
    ∀ K : ℝ, 1 ≤ K → K ≤ (2:ℝ)^(2^B:ℕ) →
    ∀ f, ((∃ n k A, Shared (Cubic.J i N) n k A ∧ f ∈ A ∧ n ≤ B ∧ k ≤ Cubic.E i*Cubic.r i)
      ∨ (∃ h s, Rational (Cubic.J i N) h s f ∧ (h ≤ 10*Cubic.r i ∨ s ≤ 2^Cubic.r i))) →
      chance F f K sample ≤ Real.exp (-(Cubic.r i/4:ℝ)) := by
  obtain ⟨a,b,c,h⟩ := Cubic.main big
  exact ⟨a,b,c,fun K hk ht f sm =>
    translate (Cubic.generate_eq (Cubic.index_spec big).1 len) ((h B len).2.2 K hk ht f sm)⟩

theorem sat {u z : ℝ} (hu : u < Real.log 108 / Real.log 48) (hz : z < Real.log 27 / Real.log 48) :
    ∃ l₀, ∀ l ≥ l₀, let i := Packed.index Packed.constant l; let o := Fixed.index l
      ∃ (hi : Packed.Fits Packed.constant l i) (ho : Fixed.factor l * Fixed.dist o ≤ l),
        l < Fixed.factor l * (2^84*Fixed.dist o) ∧
        ∀ B, ∀ len : 5*l+1 ≤ B, let sample := Packed.generate hi ho len
        ∀ K : ℝ, 1 ≤ K → K ≤ (2:ℝ)^(2^B:ℕ) →
        (∀ n k A, Shared (Fin (5*l+1)) n k A → n ≤ B → (k:ℝ) ≤ ((5*l+1:ℕ):ℝ)^u →
          ∀ f ∈ A, chance (CNF.flagged l) f K sample ≤ Real.exp (-(((5*l+1:ℕ):ℝ)^z))) ∧
        (∀ h s f, Rational (Fin (5*l+1)) h s f → (h ≤ 10*Fixed.r o ∨ s ≤ 2^Fixed.r o) →
          chance (CNF.flagged l) f K sample ≤ Real.exp (-(Fixed.r o/4:ℝ))) := by
  obtain ⟨l₀,h⟩ := Packed.main hu hz
  refine ⟨l₀,fun l hl => ?_⟩
  obtain ⟨hi,ho,hr,hk,all⟩ := h l hl
  refine ⟨hi,ho,hr,fun B len K h1 hK => ?_⟩
  obtain ⟨a,b⟩ := (all B len).2.2 K h1 hK
  constructor
  · intro n k A c hn hcost f hf
    exact translate (Packed.generate_eq hi ho len) (a f
      (Or.inl ⟨n,k,A,c,hf,hn,by exact_mod_cast hcost.trans hk⟩))
  · intro h s f c hc
    exact translate (Packed.generate_eq hi ho len) (b f h s c hc)

theorem local_cnf (big : 4096*Cubic.M 0 ≤ N) (len : N ≤ B) :
    let i := Cubic.index N
    ∀ K : ℝ, 1 ≤ K → K ≤ (2:ℝ)^(2^B:ℕ) →
    ∀ h s f, Rational (Fixed.Domain i N) h s f → (h ≤ 10*Fixed.r i ∨ s ≤ 2^Fixed.r i) →
      chance (Fixed.language i N) f K (Fixed.generate i N B) ≤ Real.exp (-(Fixed.r i/4:ℝ)) := by
  intro i K hk ht h s f c hc
  exact translate (Fixed.generate_eq i N B) (Fixed.padded (Cubic.index_spec big).1 len K hk ht f h s c hc)
#print axioms table
#print axioms sat
#print axioms local_cnf
end
end Astra.Finite.Review
