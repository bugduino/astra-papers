import Detect
namespace Iso
open Finset
noncomputable section
variable {X P J : Type} {t n : ℕ} {A : Bank X}

def count (f : Fin t → X → Bool) (x : X) :=
  ∑ i, (if f i x then 1 else 0 : ℕ)

theorem count_max (f : Fin t → X → Bool) (x : X) : count f x ≤ t := by
  have hh (i : Fin t) : (if f i x then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  simpa [count] using sum_le_sum (s:=univ) (fun i _ => hh i)

theorem count_eq (f : Fin t → X → Bool) (x : X) :
    (count f x:ℝ) = ∑ i, bit (f i x = true) := by
  unfold count
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _ => by cases h : f i x <;> simp

def counters (f : Fin t → X → Bool) : Bank X := fun w =>
  ∃ k : ℕ, (fun x => decide (count f x < k)) = w

def countCost (t n : ℕ) := t*(t+1)*(n+n+4)

theorem tally (f : Fin t → X → Bool) (h : ∀ i, Sig A n (f i)) :
    Net A (countCost t n) (counters f) := by
  induction t with
  | zero =>
    simp only [countCost,zero_mul]
    apply Net.route
    rintro _ ⟨k,rfl⟩
    exact .inr ⟨decide (0 < k),by simp [count]⟩
  | succ t ih =>
    let g (i : Fin t) := f i.succ
    let B := both (counters g) A
    have old (k : ℕ) : Sig B 0 (fun x => decide (count g x < k)) :=
      wire (.inl ⟨k,rfl⟩)
    have h₀ : Sig B n (f 0) := (h 0).pre (feeds.right _ _)
    have hh (j : Fin (t+1+1)) :
        Sig B (n+n+4) (fun x => decide (count f x < j.val)) := by
      cases j using Fin.cases with
      | zero => simpa using (fixed B false).allow (Nat.zero_le (n+n+4))
      | succ j =>
        have he : (fun x => decide (count f x < j.succ.val)) = fun x =>
            if f 0 x then decide (count g x < j.val) else decide (count g x < j.val+1) := by
          funext x
          have ha : count f x = (if f 0 x then 1 else 0) + count g x :=
            Fin.sum_univ_succ (fun i => if f i x then 1 else 0)
          rw [ha]
          cases hx : f 0 x <;> simp; omega
        rw [he]
        exact h₀.mux (old _) (old _)
    have hc := (ih g (fun i => h i.succ)).keep.link (parallel hh)
    rw [Fintype.card_fin] at hc
    apply Net.allow (hc.out ?_)
    · unfold countCost
      have he : t*(t+1)+(t+1+1) ≤ (t+1)*(t+1+1) := by nlinarith
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ he
    · rintro w ⟨k,rfl⟩
      by_cases hk : k < t+1+1
      · exact .inl ⟨⟨k,hk⟩,rfl⟩
      · exact .inr ⟨true,by funext x; simp [show count f x < k by have := count_max f x; omega]⟩

def Separates (h : V P × V J → Bool) (f : V P → Bool) :=
  (∀ x, Yes h x → f x = true) ∧ (∀ x, No h x → f x = false)

theorem threshold (h : V P × V J → Bool) (f : Fin t → V P → Bool)
    (small : ∀ i, Sig (ports id) n (f i))
    (ordered : ∀ x y, Yes h x → No h y → count f x < count f y) :
    ∃ a : V P → Bool, Sig (ports id) (countCost t n) a ∧ Separates h a := by
  classical
  by_cases hn : ∃ k, ∃ y, No h y ∧ count f y = k
  · let k := Nat.find hn
    obtain ⟨y,hy,hc⟩ := Nat.find_spec hn
    refine ⟨fun x => decide (count f x < k), (tally f small).useWire ⟨k,rfl⟩,?_,?_⟩
    · intro x hx
      exact decide_eq_true (lt_of_lt_of_eq (ordered x y hx hy) hc)
    · intro x hx
      exact decide_eq_false (not_lt.mpr (Nat.find_min' hn ⟨x,hx,rfl⟩))
  · exact ⟨_,(fixed _ true).allow (Nat.zero_le _),fun _ _ => rfl,
      fun x hx => (hn ⟨_,x,hx,rfl⟩).elim⟩

theorem learn [Fintype P] (h : V P × V J → Bool)
    {η : ℝ} (hp : 0 < η) (hs : η ≤ 1)
    (ht : ((Fintype.card P+Fintype.card P:ℕ):ℝ) < t * η^2)
    (weak : ∀ p : D (Challenges h), ∃ c, p.E (loss h n c) ≤ -2*η) :
    ∃ a : V P → Bool, Sig (ports id) (countCost t n) a ∧ Separates h a := by
  classical
  haveI : Nonempty (Tests P n) := ⟨_,(fixed (ports id) false).allow (Nat.zero_le n)⟩
  have hc : Fintype.card (Challenges h) ≤ 2^(Fintype.card P+Fintype.card P) := by
    apply (Fintype.card_subtype_le _).trans
    simp [V,Fintype.card_fun,pow_add]
  obtain ⟨cs,hcs⟩ := boost hc (loss h n) (loss_bound h n) hp hs ht weak
  apply threshold h (fun i => (cs i).val) (fun i => (cs i).property)
  intro x y hx hy
  have he := hcs ⟨(x,y),hx,hy⟩
  simp only [loss,pos,neg,sum_sub_distrib] at he
  rw [← Nat.cast_lt (α:=ℝ), count_eq, count_eq]
  exact sub_neg.mp he

end
end Iso
