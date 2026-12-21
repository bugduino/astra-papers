import ReadClock
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α β γ : Type} {Γ : Ctx α} {Δ : Ctx β} {Ξ : Ctx γ}
  {a b n : α → ℕ} {u v : α → ℤ} {p : α → Prop} {g : β → α} {k : γ → β}

structure Ext (Γ : Ctx α) (Δ : Ctx β) (g : β → α) : Prop where
  fast : ∀ {a : α → ℕ}, Fast Γ a → Fast Δ (fun z => a (g z))
  small : ∀ {a : α → ℕ}, Small Γ a → Small Δ (fun z => a (g z))
theorem Ext.step (Γ : Ctx α) (n : α → ℕ) : Ext Γ (push Γ n) Sigma.fst :=
  ⟨fun h => h.lift n, fun h => h.lift n⟩
theorem Ext.comp (h : Ext Γ Δ g) (f : Ext Δ Ξ k) : Ext Γ Ξ (fun z => g (k z)) :=
  ⟨fun u => f.fast (h.fast u),fun u => f.small (h.small u)⟩

/-- Two natural registers represent the exact difference. -/
def Signed (Γ : Ctx α) (u : α → ℤ) :=
  ∃ a b : α → ℕ, Fast Γ a ∧ Fast Γ b ∧ ∀ x, (a x:ℤ) - b x = u x
theorem Signed.ofNat (h : Fast Γ a) : Signed Γ (fun x => a x) :=
  ⟨a,_,h,.num 0,fun _ => by simp⟩
theorem Signed.add (h : Signed Γ u) (f : Signed Γ v) : Signed Γ (fun x => u x + v x) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,w⟩ := f
  exact ⟨_,_,ha.add hc,hb.add hd,fun x => by dsimp only; rw [←e,←w]; push_cast; ring⟩
theorem Signed.scale (h : Signed Γ u) (f : Fast Γ a) : Signed Γ (fun x => a x * u x) := by
  obtain ⟨b,c,hb,hc,e⟩ := h
  exact ⟨_,_,f.mul hb,f.mul hc,fun x => by dsimp only; rw [←e]; push_cast; ring⟩
theorem Signed.mask (h : Signed Γ u) (f : Test Γ p) [∀ x, Decidable (p x)] :
    Signed Γ (fun x => if p x then u x else 0) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨_,_,f.select ha (.num 0),f.select hb (.num 0),fun x => by
    by_cases q : p x <;> simp [q,e]⟩
theorem Signed.agree (h : Signed Γ u) (e : ∀ x, u x = v x) : Signed Γ v := funext e ▸ h
theorem Signed.sign {f : α → Bool} (h : Fast Γ (fun x => Radix.key _ (f x))) :
    Signed Γ (fun x => zsign (f x)) := by
  have t := h.eq (.num (Radix.key _ true))
  have s : Test Γ (fun x => f x = true) := t.iff fun x => (Radix.inj Bool).eq_iff
  exact ⟨_,_,s.select (.num 1) (.num 0),s.select (.num 0) (.num 1),
    fun x => by cases u : f x <;> simp [u,zsign]⟩

theorem Fast.finSum (h : Fast Γ n) (s : Small Γ n) (f : ∀ x, Fin (n x+1) → ℕ)
    (w : Fast (push Γ n) (fun z => f z.1 z.2)) :
    Fast Γ (fun x => ∑ j, f x j) := by
  let t (x : α) (j : ℕ) := if h : j < n x+1 then f x ⟨j,h⟩ else 0
  have ht : Fast (push Γ n) (fun z => t z.1 z.2.val) :=
    w.congr fun z => by simp [t,z.2.isLt]
  apply (h.total s t ht).congr
  intro x
  rw [←Fin.sum_univ_eq_sum_range (t x) (n x+1)]
  exact sum_congr rfl fun j _ => by simp [t,j.isLt]

theorem Signed.finSum (h : Fast Γ n) (s : Small Γ n) (f : ∀ x, Fin (n x+1) → ℤ)
    (w : Signed (push Γ n) (fun z => f z.1 z.2)) :
    Signed Γ (fun x => ∑ j, f x j) := by
  obtain ⟨a,b,ha,hb,e⟩ := w
  refine ⟨_,_,h.finSum s (fun x i => a ⟨x,i⟩) ha,h.finSum s (fun x i => b ⟨x,i⟩) hb,?_⟩
  intro x
  rw [Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  exact sum_congr rfl fun j _ => e ⟨x,j⟩

structure Domain (Γ : Ctx α) (A : α → Type) [∀ x, Radix (A x)] : Prop where
  length : Fast Γ (fun x => Radix.size (A x))
  bound : Small Γ (fun x => Radix.size (A x))
  pos : ∀ x, 0 < Radix.size (A x)

variable {A : α → Type} [∀ x, Radix (A x)]
theorem Domain.extend (h : Domain Γ A) (e : Ext Γ Δ g) :
    Domain Δ (fun z => A (g z)) :=
  ⟨e.fast h.length,e.small h.bound,fun _ => h.pos _⟩

theorem Domain.sum [∀ x, Fintype (A x)] (h : Domain Γ A) (f : ∀ x, A x → ℤ)
    (q : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ i : ∀ y, A (g y), Fast Δ (fun y => Radix.key _ (i y)) → Signed Δ (fun y => f (g y) (i y))) :
    Signed Γ (fun x => ∑ j, f x j) := by
  let n (x : α) := Radix.size (A x) - 1
  have eq (x : α) : n x + 1 = Radix.size (A x) := Nat.sub_add_cancel (h.pos x)
  let r (x : α) : Fin (n x+1) ≃ A x := (finCongr (eq x)).trans (@Radix.code (A x) _).symm
  have s : Small Γ n := h.bound.mono fun _ => Nat.sub_le ..
  have hi : Fast (push Γ n) (fun z => Radix.key _ (r z.1 z.2)) := by
    apply (Fast.counter s).congr
    intro z; simp [r,Radix.key]
  have w := q (Ext.step Γ n) (fun z => r z.1 z.2) hi
  apply (Signed.finSum (h.length.sub (.num 1)) s (fun x j => f x (r x j)) w).agree
  exact fun x => Equiv.sum_comp (r x) (f x)
#print axioms Domain.sum
end
end PriceTime
