import Clock
namespace PriceTime
open Finset
variable {α : Type} {Γ : Ctx α} {a b d : α → ℕ}
abbrev Step (n : α → ℕ) := (x : α) × Fin (n x+1)
def push (Γ : Ctx α) (n : α → ℕ) : Ctx (Step n) :=
  ⟨fun z => Γ.size z.1,fun z => z.2.val :: Γ.args z.1⟩
variable {n : α → ℕ}
lemma Small.lift (h : Small Γ a) (n : α → ℕ) :
    Small (push Γ n) (fun z => a z.1) := by
  obtain ⟨p,hp,u⟩ := h
  exact ⟨p,hp,fun z => u z.1⟩
lemma Small.counter (s : Small Γ n) :
    Small (push Γ n) (fun z => z.2.val) :=
  (s.lift n).mono fun z => Nat.le_of_lt_succ z.2.isLt

lemma Small.scan (s : Small Γ n) {f : α → ℕ → ℕ}
    (h : Small (push Γ n) (fun z => f z.1 z.2.val)) :
    Small Γ (fun x => ∑ j ∈ range (n x+1), f x j) := by
  obtain ⟨p,hp,u⟩ := h
  apply ((s.add (.num 1)).mul (show Small Γ (fun x => p (Γ.size x)) from ⟨p,hp,fun _ => le_rfl⟩)).mono
  intro x
  have H := sum_le_card_nsmul (range (n x+1)) (f x) (p (Γ.size x))
    (fun j hj => u ⟨x,⟨j,mem_range.mp hj⟩⟩)
  simpa only [card_range] using H

lemma sumSize (s : Small Γ n) {f : α → ℕ → ℕ}
    (h : Small (push Γ n) (fun z => width (f z.1 z.2.val))) :
    Small Γ (fun x => width (∑ j ∈ range (n x+1), f x j)) := by
  obtain ⟨p,hp,u⟩ := h
  have hx : Small Γ (fun x => p (Γ.size x)) := ⟨p,hp,fun _ => le_rfl⟩
  apply (((s.add (.num 1)).add hx).add (.num 1)).mono
  intro x
  apply width_le
  have q : ∀ j ∈ range (n x+1), f x j ≤ 2 ^ p (Γ.size x) :=
    fun j hj => (natBound _).le.trans (Nat.pow_le_pow_right (by decide)
      (u ⟨x,⟨j,mem_range.mp hj⟩⟩))
  have t := sum_le_card_nsmul _ _ _ q
  rw [card_range] at t
  rw [pow_add]
  exact t.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

namespace Fast
lemma counter (s : Small Γ n) : Fast (push Γ n) (fun z => z.2.val) :=
  arg 0 (fun _ => rfl) s.counter.widths
lemma add (u : Fast Γ a) (v : Fast Γ b) : Fast Γ (fun x => a x + b x) := bin .plus u v
lemma sub (u : Fast Γ a) (v : Fast Γ b) : Fast Γ (fun x => a x - b x) := bin .minus u v
lemma mul (u : Fast Γ a) (v : Fast Γ b) : Fast Γ (fun x => a x * b x) := bin .times u v
lemma div (u : Fast Γ a) (v : Fast Γ b) : Fast Γ (fun x => a x / b x) := bin .divide u v
lemma mod (u : Fast Γ a) (v : Fast Γ b) : Fast Γ (fun x => a x % b x) := bin .rem u v
lemma log (u : Fast Γ a) : Fast Γ (fun x => Nat.log 2 (a x)) := bin .log u (.num 0)
lemma pow (u : Fast Γ a) (k : ℕ) : Fast Γ (fun x => (a x)^k) := u.power (.num k) (.num k)
lemma congr (u : Fast Γ a) (h : ∀ x, a x = b x) : Fast Γ b := funext h ▸ u

lemma total (u : Fast Γ n) (s : Small Γ n) (f : α → ℕ → ℕ)
    (h : Fast (push Γ n) (fun z => f z.1 z.2.val)) :
    Fast Γ (fun x => ∑ j ∈ range (n x+1), f x j) := by
  obtain ⟨q,eq,tq,wq⟩ := u
  obtain ⟨p,ep,tp,wp⟩ := h
  have ez (x) : (Code.total q p).run (Γ.args x) = ∑ j ∈ range (n x+1), f x j := by
    rw [Code.run,eq]
    exact sum_congr rfl fun j hj => ep ⟨x,⟨j,mem_range.mp hj⟩⟩
  have hw := sumSize s (f:=f) wp
  refine ⟨.total q p,ez,?_,hw⟩
  simp only [Code.time,ez,eq]
  apply tq.add
  apply s.scan
  exact tp.add ((((wq.lift n).add (hw.lift n)).add (.num 1)).pow 2)

lemma last (u : Fast Γ n) (s : Small Γ n) (P : α → ℕ → Prop) [∀ x, DecidablePred (P x)]
    (h : Fast (push Γ n) (fun z => if P z.1 z.2.val then 1 else 0)) :
    Fast Γ (fun x => Nat.findGreatest (P x) (n x)) := by
  obtain ⟨q,eq,tq,wq⟩ := u
  obtain ⟨p,ep,tp,wp⟩ := h
  refine ⟨.last q p,?_,?_,(s.mono (b:=fun x => Nat.findGreatest (P x) (n x))
      (fun x => Nat.findGreatest_le _)).widths⟩
  · intro x
    rw [Code.run,eq]
    have e (k) (hk : k ≤ n x) : p.run (k::Γ.args x) ≠ 0 ↔ P x k := by
      have hh := ep ⟨x,⟨k,Nat.lt_succ_of_le hk⟩⟩
      change p.run (k::Γ.args x) = (if P x k then 1 else 0) at hh
      rw [hh]; by_cases hp : P x k <;> simp [hp]
    have h' : ∀ n', n' ≤ n x →
        Nat.findGreatest (fun j => p.run (j::Γ.args x) ≠ 0) n' = Nat.findGreatest (P x) n' := by
      intro j hj
      induction j with
      | zero => rfl
      | succ i hyp =>
        by_cases he : P x (i+1)
        · rw [Nat.findGreatest_eq (P:=fun j => p.run (j::Γ.args x) ≠ 0) ((e _ hj).mpr he),Nat.findGreatest_eq he]
        · rw [Nat.findGreatest_of_not (P:=fun j => p.run (j::Γ.args x) ≠ 0) (mt (e _ hj).mp he),Nat.findGreatest_of_not he,hyp (by omega)]
    exact h' _ le_rfl
  · simp only [Code.time,eq]
    apply tq.add
    apply s.scan
    have H : Small (push Γ n) (fun z => width (p.run ((push Γ n).args z))) := by
      simp only [ep]; exact wp
    exact tp.add ((((wq.lift n).add H).add (.num 1)).pow 2)
end Fast
end PriceTime
