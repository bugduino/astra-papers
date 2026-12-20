import Rows

/-! A trace records only the slopes realized at sampled points. Shared uses
read the same wire. No decisions at unobserved inputs are required. -/

namespace Astra.Finite
noncomputable section
open Classical Finset Submodule Module
variable {I X : Type}

structure Gate (I X : Type) where
  u : X → V I
  z : X → V I
  branch : ∀ x, z x = 0 ∨ z x = u x

abbrev Tape (I X : Type) := List (Gate I X)

inductive Wire (l : Tape I X) : (X → V I) → Prop
  | fixed (v : V I) : Wire l (fun _ => v)
  | read {g : Gate I X} : g ∈ l → Wire l g.z
  | add {a b} : Wire l a → Wire l b → Wire l (a+b)
  | sub {a b} : Wire l a → Wire l b → Wire l (a-b)
  | scale {a} (c : ℝ) : Wire l a → Wire l (c • a)

inductive Ordered : Tape I X → Prop
  | nil : Ordered []
  | next {l : Tape I X} {g} : Ordered l → Wire l g.u → Ordered (l ++ [g])

def Live (S : Set X) (g : Gate I X) : Prop :=
  (∃ x ∈ S, g.z x ≠ 0) ∧ (∃ y ∈ S, g.z y ≠ g.u y)

def count (S : Set X) (l : Tape I X) : ℕ := l.countP (fun g => decide (Live S g))

def Stable (S : Set X) (U : Space I) (f : X → V I) :=
  ∀ x ∈ S, ∀ y ∈ S, f x - f y ∈ U

def Safe (S : Set X) (U : Space I) (l : Tape I X) :=
  ∀ g ∈ l, Stable S U g.z

variable {S T : Set X} {U W : Space I} {l b t : Tape I X} {g : Gate I X} {f : X → V I}

lemma Live.mono (h : Live T g) (ht : T ⊆ S) : Live S g := by
  obtain ⟨⟨x,hx,p⟩,y,hy,q⟩ := h
  exact ⟨⟨x,ht hx,p⟩,y,ht hy,q⟩

lemma inactive (h : ¬ Live S g) :
    (∀ x ∈ S, g.z x = 0) ∨ ∀ x ∈ S, g.z x = g.u x := by
  unfold Live at h
  by_cases z : ∃ x ∈ S, g.z x ≠ 0
  · have : ¬ ∃ y ∈ S, g.z y ≠ g.u y := fun e => h ⟨z,e⟩
    push_neg at this
    exact .inr this
  · push_neg at z
    exact .inl z

@[simp] lemma count_nil (S : Set X) : count (I:=I) S [] = 0 := rfl
@[simp] lemma count_cons (S : Set X) (g : Gate I X) (l) :
    count S (g::l) = count S l + if Live S g then 1 else 0 := by
  simp [count,List.countP_cons]

@[simp] lemma count_append (S : Set X) (l b : Tape I X) :
    count S (l++b) = count S l + count S b := by simp [count]

lemma count_mono (ht : T ⊆ S) (l : Tape I X) : count T l ≤ count S l := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [count_cons]
    split_ifs with h k
    · omega
    · exact (k (h.mono ht)).elim
    all_goals omega

lemma count_le (S : Set X) (l : Tape I X) : count S l ≤ l.length :=
  List.countP_le_length

lemma prefix_at {n} (hn : n ≤ count S l) :
    ∃ b t, l = b ++ t ∧ count S b = n := by
  induction l generalizing n with
  | nil => exact ⟨[],[],rfl,by symm; simpa using hn⟩
  | cons g l ih =>
    by_cases h : n = 0
    · exact ⟨[],_,rfl,h.symm⟩
    rw [count_cons] at hn
    obtain ⟨b,t,rfl,hb⟩ := ih (n:=n - if Live S g then 1 else 0) (by split_ifs at * <;> omega)
    exact ⟨g::b,t,rfl,by rw [count_cons,hb]; split_ifs <;> omega⟩

lemma Wire.weaken (hf : Wire b f) (h : ∀ g ∈ b, g ∈ l) : Wire l f := by
  induction hf with
  | fixed => exact .fixed _
  | read hg => exact .read (h _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | sub _ _ h1 h2 => exact .sub h1 h2
  | scale _ _ ih => exact .scale _ ih

lemma Ordered.final (h : Ordered (b ++ [g])) : Ordered b ∧ Wire b g.u := by
  generalize he : b ++ [g] = ls at h
  cases h with
  | nil => simp at he
  | @next l a prev mem =>
    have e : g = a ∧ b = l := by simpa using congrArg List.reverse he
    rw [e.1,e.2]
    exact ⟨prev,mem⟩

lemma Ordered.cut (h : Ordered (b ++ t)) : Ordered b := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t g ih =>
    rw [← List.append_assoc] at h
    exact ih h.final.1

lemma Safe.part (h : Safe S U (b++t)) : Safe S U b :=
  fun a ha => h a (List.mem_append_left _ ha)

lemma Safe.restrict (h : Safe S U l) (ht : T ⊆ S) : Safe T U l :=
  fun g hg x hx y hy => h g hg x (ht hx) y (ht hy)

lemma Wire.stable (hf : Wire l f) (hs : Safe S U l) : Stable S U f := by
  intro x hx y hy
  induction hf with
  | fixed => simp
  | read hg => exact hs _ hg x hx y hy
  | add _ _ ha hb =>
    simp only [Pi.add_apply,add_sub_add_comm]
    exact U.add_mem ha hb
  | sub _ _ ha hb =>
    simp only [Pi.sub_apply,sub_sub_sub_comm]
    exact U.sub_mem ha hb
  | scale c _ ha =>
    simp only [Pi.smul_apply,← smul_sub]
    exact U.smul_mem c ha

lemma Live.members (h : Live S g) (hu : Stable S U g.u) (hz : Stable S U g.z)
    (x : X) (hx : x ∈ S) : g.u x ∈ U ∧ g.z x ∈ U := by
  obtain ⟨⟨y,hy,ny⟩,w,hw,nw⟩ := h
  have zw := (g.branch w).resolve_right nw
  have uy := (g.branch y).resolve_left ny
  have mem (a) (ha : a ∈ S) : g.z a ∈ U := by
    simpa [zw] using hz a ha w hw
  have h1 := mem y hy
  rw [uy] at h1
  exact ⟨by simpa using U.add_mem (hu x hx y hy) h1,mem x hx⟩

lemma Safe.no_live (hs : Safe S ⊥ l) : count S l = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have hz : ¬ Live S g := by
      rintro ⟨⟨x,hx,p⟩,y,hy,q⟩
      have hh := hs g (by simp) x hx y hy
      rw [(g.branch y).resolve_right q,sub_zero,Submodule.mem_bot] at hh
      exact p hh
    simp [hz,ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))]

end
end Astra.Finite
