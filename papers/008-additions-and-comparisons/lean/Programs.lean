import Growth
namespace Astra
noncomputable section
open Classical Finset Submodule Real
variable {I : Type} [Fintype I]

/-- Every step retains all previous wires. Constants and linear operations
cost zero. Any finite fan-in can be expanded into free additions and scalings.
A rectifier is a comparison with zero. -/
inductive Signed (I : Type) : ℕ → Set (Fn I) → Prop
  | start : Signed I 0 ∅
  | var {n A} : Signed I n A → (i : I) → Signed I n (insert (fun x => x i) A)
  | const {n A} : Signed I n A → (c : ℝ) → Signed I n (insert (fun _ => c) A)
  | scale {n A f} : Signed I n A → f ∈ A → (c : ℝ) → Signed I n (insert (c • f) A)
  | add {n A f g} : Signed I n A → f ∈ A → g ∈ A → Signed I n (insert (f+g) A)
  | max {n A f g} : Signed I n A → f ∈ A → g ∈ A → Signed I (n+1) (insert (high f g) A)
  | min {n A f g} : Signed I n A → f ∈ A → g ∈ A →
      Signed I (n+1) (insert (fun x => Min.min (f x) (g x)) A)

/-- Arbitrary positive real constants, products and divisions are free. -/
inductive Positive (I : Type) : ℕ → Set (Fn I) → Prop
  | start : Positive I 0 ∅
  | var {n A} : Positive I n A → (i : I) → Positive I n (insert (fun x => x i) A)
  | const {n A} : Positive I n A → {c : ℝ} → 0 < c → Positive I n (insert (fun _ => c) A)
  | mul {n A f g} : Positive I n A → f ∈ A → g ∈ A → Positive I n (insert (f*g) A)
  | div {n A f g} : Positive I n A → f ∈ A → g ∈ A → Positive I n (insert (f/g) A)
  | add {n A f g} : Positive I n A → f ∈ A → g ∈ A → Positive I (n+1) (insert (f+g) A)

def zoom (x : V I) : V I := fun i => exp (x i)
def logs (f : Fn I) : Fn I := fun x => log (f (zoom x))

variable {n : ℕ} {A : Set (Fn I)} {S : Reg I} {f g : Fn I}

lemma Positive.pos (h : Positive I n A) (x : V I) (hx : ∀ i, 0 < x i) :
    ∀ f ∈ A, 0 < f x := by
  induction h with
  | start => simp
  | var _ i ih => exact Set.forall_mem_insert.mpr ⟨hx i,ih⟩
  | const _ hc ih => exact Set.forall_mem_insert.mpr ⟨hc,ih⟩
  | mul _ hf hg ih => exact Set.forall_mem_insert.mpr ⟨mul_pos (ih _ hf) (ih _ hg),ih⟩
  | div _ hf hg ih => exact Set.forall_mem_insert.mpr ⟨div_pos (ih _ hf) (ih _ hg),ih⟩
  | add _ hf hg ih => exact Set.forall_mem_insert.mpr ⟨add_pos (ih _ hf) (ih _ hg),ih⟩

lemma Positive.p (h : Positive I n A) (hf : f ∈ A) (x : V I) :
    0 < f (zoom x) := h.pos _ (fun _ => exp_pos _) _ hf

lemma log_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |log (x+y) - max (log x) (log y)| ≤ log 2 := by
  have hm := hx.trans_le (le_max_left x y)
  have he : log (max x y) = max (log x) (log y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (log_le_log hx h)]
    · rw [max_eq_left h,max_eq_left (log_le_log hy h)]
  rw [← he,abs_of_nonneg (sub_nonneg.mpr (log_le_log hm
    (max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx.le))))]
  have hh : log (x+y) ≤ log (2 * max x y) :=
    log_le_log (add_pos hx hy) (by linarith [le_max_left x y,le_max_right x y])
  rw [log_mul (by norm_num) hm.ne'] at hh
  linarith

def Compiled (n : ℕ) (S : Reg I) :=
  ∃ l : List (Fn I), Run ⊤ ⊥ l S ∧ l.length = n

lemma Compiled.next {u : Fn I} (h : Compiled n S) (hu : Ready ⊤ S u) :
    Compiled (n+1) (store S u) := by
  obtain ⟨l,hl,rfl⟩ := h
  exact ⟨l++[u],hl.join (.step hu (.nil _)),by simp⟩

lemma Positive.compile (h : Positive I n A) :
    ∃ S, Compiled n S ∧ ∀ f ∈ A, Known S (logs f) := by
  induction h with
  | start => exact ⟨⊥,⟨[],.nil _,rfl⟩,by simp⟩
  | var _ i ih =>
    obtain ⟨S,hs,hh⟩ := ih
    refine ⟨S,hs,Set.forall_mem_insert.mpr ⟨?_,hh⟩⟩
    have hv : logs (fun x : V I => x i) = (fun x => x i) := funext fun x => log_exp (x i)
    rw [hv]
    exact Known.var S i
  | @const n A h c hc ih =>
    obtain ⟨S,hs,hh⟩ := ih
    exact ⟨S,hs,Set.forall_mem_insert.mpr ⟨Known.const S (log c),hh⟩⟩
  | @mul n A f g h hf hg ih =>
    obtain ⟨S,hs,hh⟩ := ih
    have eq : logs (f*g) = logs f + logs g :=
      funext fun x => log_mul (h.p hf x).ne' (h.p hg x).ne'
    exact ⟨S,hs,Set.forall_mem_insert.mpr ⟨eq.symm ▸ (hh _ hf).add (hh _ hg),hh⟩⟩
  | @div n A f g h hf hg ih =>
    obtain ⟨S,hs,hh⟩ := ih
    have eq : logs (f/g) = logs f - logs g :=
      funext fun x => log_div (h.p hf x).ne' (h.p hg x).ne'
    exact ⟨S,hs,Set.forall_mem_insert.mpr ⟨eq.symm ▸ (hh _ hf).sub (hh _ hg),hh⟩⟩
  | @add n A f g h hf hg ih =>
    obtain ⟨S,hs,hh⟩ := ih
    obtain ⟨u,hu,ha⟩ := (hh _ hf).highest (hh _ hg)
    have hcl : close (logs (f+g)) (high (logs f) (logs g)) (log 2) :=
      fun x => log_pair (h.p hf x) (h.p hg x)
    exact ⟨_,hs.next hu,Set.forall_mem_insert.mpr
      ⟨ha.change hcl,fun _ hy => (hh _ hy).incl le_sup_left⟩⟩

lemma Signed.compile (h : Signed I n A) :
    ∃ S, Compiled n S ∧ ∀ f ∈ A, Known S f := by
  induction h with
  | start => exact ⟨⊥,⟨[],.nil _,rfl⟩,by simp⟩
  | var _ i ih =>
    obtain ⟨S,hs,hh⟩ := ih
    exact ⟨S,hs,Set.forall_mem_insert.mpr ⟨Known.var S i,hh⟩⟩
  | const _ c ih =>
    obtain ⟨S,hs,hh⟩ := ih
    exact ⟨S,hs,Set.forall_mem_insert.mpr ⟨Known.const S c,hh⟩⟩
  | scale _ hf c ih =>
    obtain ⟨S,hs,hh⟩ := ih
    exact ⟨S,hs,Set.forall_mem_insert.mpr ⟨(hh _ hf).scale c,hh⟩⟩
  | add _ hf hg ih =>
    obtain ⟨S,hs,hh⟩ := ih
    exact ⟨S,hs,Set.forall_mem_insert.mpr ⟨(hh _ hf).add (hh _ hg),hh⟩⟩
  | max _ hf hg ih =>
    obtain ⟨S,hs,hh⟩ := ih
    obtain ⟨u,hu,ha⟩ := (hh _ hf).highest (hh _ hg)
    exact ⟨_,hs.next hu,Set.forall_mem_insert.mpr
      ⟨ha,fun _ hy => (hh _ hy).incl le_sup_left⟩⟩
  | @min n A f g _ hf hg ih =>
    obtain ⟨S,hs,hh⟩ := ih
    obtain ⟨u,hu,ha⟩ := (hh _ hf).highest (hh _ hg)
    refine ⟨_,hs.next hu,Set.forall_mem_insert.mpr
      ⟨?_,fun _ hy => (hh _ hy).incl le_sup_left⟩⟩
    have heq : (fun x => Min.min (f x) (g x)) = f + g - high f g := by
      ext x
      simp only [Pi.sub_apply,Pi.add_apply,high]
      rcases le_total (f x) (g x) with h|h
      · rw [max_eq_right h,min_eq_left h]; ring
      · rw [max_eq_left h,min_eq_right h]; ring
    rw [heq]
    exact (((hh _ hf).add (hh _ hg)).incl le_sup_left).sub ha

#print axioms Signed.compile
#print axioms Positive.compile
end
end Astra
