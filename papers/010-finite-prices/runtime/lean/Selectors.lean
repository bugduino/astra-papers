import IndexClock
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option maxHeartbeats 200000
variable {α : Type} {Γ : Ctx α} {a b d n : α → ℕ} {P Q : α → Prop}

lemma Fast.lift (ha : Fast Γ a) (n : α → ℕ) :
    Fast (push Γ n) (fun z => a z.1) := by
  obtain ⟨p,h,t,s⟩ := ha
  exact ⟨p.tail,fun z => h z.1,(Small.num 1).add (t.lift n),s.lift n⟩

lemma Test.lift (h : Test Γ P) (n : α → ℕ) : Test (push Γ n) (fun z => P z.1) :=
  Fast.lift h n
lemma Test.iff (h : Test Γ P) (e : ∀ x, P x ↔ Q x) : Test Γ Q := by
  have t : P = Q := funext fun x => propext (e x)
  exact t ▸ h

lemma Test.not (h : Test Γ P) : Test Γ (fun x => ¬ P x) := by
  unfold Test at *
  apply ((Fast.num 1).sub h).congr
  intro x; by_cases u : P x <;> simp [u]
lemma Test.imp (h : Test Γ P) (g : Test Γ Q) :
    Test Γ (fun x => P x → Q x) :=
  (h.and g.not).not.iff fun _ => by tauto
lemma Fast.lt (ha : Fast Γ a) (hb : Fast Γ b) :
    Test Γ (fun x => a x < b x) := (hb.le ha).not.iff fun _ => Nat.not_le
lemma Fast.eq (ha : Fast Γ a) (hb : Fast Γ b) :
    Test Γ (fun x => a x = b x) := ((ha.le hb).and (hb.le ha)).iff fun _ => le_antisymm_iff.symm
lemma Test.select (h : Test Γ P) (u : Fast Γ a) (v : Fast Γ b) :
    Fast Γ (fun x => if P x then a x else b x) := by
  have g := h.not
  unfold Test at *
  apply ((h.mul u).add (g.mul v)).congr
  intro x; by_cases t : P x <;> simp [t]

lemma allCheck (u : Fast Γ n) (s : Small Γ n) (p : α → ℕ → Prop)
    (h : Test (push Γ n) (fun z => p z.1 z.2.val)) :
    Test Γ (fun x => ∀ j ≤ n x, p x j) := by
  have a := u.total s (fun x j => if p x j then 0 else 1) (by
    unfold Test at h
    apply ((Fast.num 1).sub h).congr
    intro z; by_cases h : p z.1 z.2.val <;> simp [h])
  apply (a.eq (.num 0)).iff
  intro x
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Nat.lt_succ_iff]

lemma firstCheck (u : Fast Γ n) (s : Small Γ n)
    (p : α → ℕ → Prop) (h : Test (push Γ n) (fun z => p z.1 (n z.1-z.2.val)))
    (yes : ∀ x, p x (a x)) (le : ∀ x, a x ≤ n x)
    (minimal : ∀ x j, p x j → a x ≤ j) :
    Fast Γ a := by
  have g := u.search s (fun x j => p x (n x-j)) h
  apply (u.sub g).congr
  intro x
  have H := le x
  have e : Nat.findGreatest (fun j => p x (n x-j)) (n x) = n x - a x := by
    refine Nat.findGreatest_eq_iff.mpr ⟨by omega,?_,?_⟩
    · intro _
      rw [Nat.sub_sub_self H]; exact yes x
    · intro j hj _ hp
      have := minimal x _ hp
      omega
  rw [e,Nat.sub_sub_self H]

lemma trial (u : Fast Γ n) (s : Small Γ n) : Test Γ (fun x => (n x).Prime) := by
  have m := Fast.counter s
  have y := u.lift n
  have e := allCheck u s (fun x i => 2 ≤ i → i < n x → ¬n x % i = 0)
    (((Fast.num 2).le m).imp ((m.lt y).imp ((y.mod m).eq (.num 0)).not))
  apply (((Fast.num 2).le u).and e).iff
  intro x
  rw [Nat.prime_def_lt']
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => ⟨h.1,fun j hj lt => h.2 j lt.le hj lt⟩,
    fun h => ⟨h.1,fun j _ => h.2 j⟩⟩

theorem firstPrime (v : Fast Γ a) (s : Small Γ a)
    (yes : ∀ x, (b x).Prime ∧ a x < b x ∧ b x ≤ 2*a x)
    (least : ∀ x (j : ℕ), j.Prime ∧ a x < j ∧ j ≤ 2*a x → b x ≤ j) :
    Fast Γ b := by
  have h := (Fast.num 2).mul v
  have b := (Small.num 2).mul s
  let r := fun x => 2*a x
  have m := (h.lift r).sub (Fast.counter b)
  have sm := (b.lift r).mono (b:=fun z => r z.1-z.2.val) fun _ => Nat.sub_le ..
  apply firstCheck h b (fun x j => j.Prime ∧ a x < j ∧ j ≤ r x)
  · exact (trial m sm).and (((v.lift r).lt m).and (m.le (h.lift r)))
  · exact yes
  · exact fun x => (yes x).2.2
  · exact least

theorem fieldPrime (u : Fast Γ a) (s : Small Γ a) (pos : ∀ x, 0 < a x) :
    Fast Γ (fun x => prime (pos x)) :=
  firstPrime (u.pow 100) (s.pow 100) (fun x => prime_spec (pos x))
    (fun x _ h => Nat.find_min' (bertrand (pos x)) h)

lemma ztest (u : Fast Γ a) (v : Fast Γ b) (s : Small Γ b) :
    Test Γ (fun x => separates (p:=b x) (a x)) := by
  have e := ((u.mod v).eq ((Fast.num 0).mod v)).not
  have x := u.lift b
  have y := v.lift b
  have i := Fast.counter s
  have w := s.lift b
  have j := Fast.counter w
  have f := (x.power i s.counter).mod y
  have g := ((x.lift _).power j w.counter).mod (y.lift _)
  have z := allCheck y w
    (fun q k => k < b q.1 - 1 → (a q.1)^q.2.val % b q.1 = (a q.1)^k % b q.1 → q.2.val = k)
    ((j.lt ((y.lift _).sub (.num 1))).imp (((f.lift _).eq g).imp ((i.lift _).eq j)))
  have l := allCheck v s
    (fun t m => m < b t-1 → ∀ k ≤ b t, k < b t-1 →
        a t^m % b t = a t^k % b t → m = k)
    ((i.lt (y.sub (.num 1))).imp z)
  apply (e.and l).iff
  intro t
  have he (m k : ℕ) : (a t : ZMod (b t))^m = (a t : ZMod (b t))^k ↔
      a t^m % b t = a t^k % b t := by
    rw [←Nat.cast_pow,←Nat.cast_pow,ZMod.natCast_eq_natCast_iff']
  have hz : (a t : ZMod (b t)) ≠ 0 ↔ ¬a t % b t = 0 % b t := by
    rw [←ZMod.natCast_eq_natCast_iff',Nat.cast_zero]
  unfold separates
  rw [hz]
  exact and_congr_right fun _ => ⟨fun H a b h => H a.val (by omega) a.isLt b.val
    (by omega) b.isLt ((he ..).mp h), fun H i _ hi j _ hj h =>
      H ⟨i,hi⟩ ⟨j,hj⟩ ((he ..).mpr h)⟩

theorem fieldRoot (v : Fast Γ b) (s : Small Γ b) (hp : ∀ x, (b x).Prime) :
    Fast Γ (fun x => root (hp x)) := by
  have m := (v.lift b).sub (Fast.counter s)
  apply firstCheck v s (fun x j => j < b x ∧ separates (p:=b x) j)
  · exact (m.lt (v.lift b)).and (ztest m (v.lift b) (s.lift b))
  · intro x; exact root_spec (hp x)
  · intro x; exact (root_spec (hp x)).1.le
  · intro x j hj; exact Nat.find_min' (primitive (hp x)) hj

#print axioms fieldPrime
#print axioms fieldRoot
end
end PriceTime
