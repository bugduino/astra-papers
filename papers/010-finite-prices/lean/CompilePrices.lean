import Lines
namespace Astra.Finite
noncomputable section
open Classical Finset Real
variable {J : Type} [Fintype J]

/-- First index counts every gate including leaves. Second counts additions.
A state is persistent, so both arguments may reference any earlier value. -/
inductive Shared (J : Type) : ℕ → ℕ → Set (Fn J) → Prop
  | start : Shared J 0 0 ∅
  | var {n k A} : Shared J n k A → (j : J) → Shared J (n+1) k (insert (fun x => x j) A)
  | const {n k A} : Shared J n k A → {c : ℝ} → 0 < c →
      Shared J (n+1) k (insert (fun _ => c) A)
  | mul {n k A f g} : Shared J n k A → f ∈ A → g ∈ A →
      Shared J (n+1) k (insert (f*g) A)
  | div {n k A f g} : Shared J n k A → f ∈ A → g ∈ A →
      Shared J (n+1) k (insert (f/g) A)
  | add {n k A f g} : Shared J n k A → f ∈ A → g ∈ A →
      Shared J (n+1) (k+1) (insert (f+g) A)

variable {n k : ℕ} {A : Set (Fn J)} {f g : Fn J} {a b : Family J}
    {l : Tape (Option J) (V J)}

omit [Fintype J] in
theorem Shared.forget (p : Shared J n k A) : Positive J k A ∧ k ≤ n := by
  induction p with
  | start => exact ⟨.start,le_rfl⟩
  | var _ j h => exact ⟨h.1.var j,Nat.le_succ_of_le h.2⟩
  | const _ hc h => exact ⟨h.1.const hc,Nat.le_succ_of_le h.2⟩
  | mul _ u v h => exact ⟨h.1.mul u v,Nat.le_succ_of_le h.2⟩
  | div _ u v h => exact ⟨h.1.div u v,Nat.le_succ_of_le h.2⟩
  | add _ u v h => exact ⟨h.1.add u v,Nat.succ_le_succ h.2⟩

def lg (x : ℝ) := log x / log 2
def prices (p : V J) : V J := fun j => exp (p j * log 2)

lemma lp : 0 < log 2 := log_pos (by norm_num)
omit [Fintype J] in
lemma prices_pos (p : V J) (i) : 0 < prices p i := exp_pos _

structure Tracks (n : ℕ) (f : Fn J) (a : Family J) : Prop where
  pos : ∀ p, 0 < f (prices p)
  reg : Regular n a
  err : ∀ p, |lg (f (prices p)) - value (a p) p| ≤ 2^n

lemma Tracks.up (t : Tracks n f a) : Tracks (n+1) f a :=
  ⟨t.pos,t.reg.up (by omega),fun p => (t.err p).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

lemma Tracks.mul (ha : Tracks n f a) (hb : Tracks n g b) :
    Tracks (n+1) (f*g) (a+b) := by
  refine ⟨fun p => mul_pos (ha.pos p) (hb.pos p),ha.reg.plus hb.reg,fun p => ?_⟩
  rw [Pi.mul_apply,lg,log_mul (ha.pos p).ne' (hb.pos p).ne',add_div,
    Pi.add_apply,value_add,add_sub_add_comm,pow_succ]
  apply (abs_add_le _ _).trans
  exact (add_le_add (ha.err p) (hb.err p)).trans (by linarith)

lemma Tracks.div (ha : Tracks n f a) (hb : Tracks n g b) :
    Tracks (n+1) (f/g) (a-b) := by
  refine ⟨fun p => div_pos (ha.pos p) (hb.pos p),ha.reg.minus hb.reg,fun p => ?_⟩
  rw [Pi.div_apply,lg,log_div (ha.pos p).ne' (hb.pos p).ne',sub_div,
    Pi.sub_apply,value_sub,sub_sub_sub_comm,pow_succ]
  apply (abs_sub _ _).trans
  exact (add_le_add (ha.err p) (hb.err p)).trans (by linarith)

lemma Tracks.add (ha : Tracks n f a) (hb : Tracks n g b) :
    Tracks (n+1) (f+g) (chooseL a b) := by
  refine ⟨fun p => add_pos (ha.pos p) (hb.pos p),
    (ha.reg.higher hb.reg).up (by omega),fun p => ?_⟩
  have one : |lg (f (prices p)+g (prices p)) -
      max (lg (f (prices p))) (lg (g (prices p)))| ≤ 1 := by
    unfold lg
    rw [max_div_div_right lp.le,← sub_div,abs_div,abs_of_pos lp,div_le_iff₀ lp,one_mul]
    exact log_pair (ha.pos p) (hb.pos p)
  rw [Pi.add_apply,choose_value,pow_succ]
  exact (abs_sub_le _ _ _).trans ((add_le_add one (maximum_bound (ha.err p)
    (hb.err p))).trans (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]))

def coordinate (j : J) : Line J := fun y => if y = some j then 1 else 0
def flat (c : ℝ) : Line J := fun y => if y = none then lg c else 0

@[simp] lemma coord_eval (j : J) (p : V J) : value (coordinate j) p = p j := by
  simp [value,coordinate,ite_mul]
@[simp] lemma flat_eval (c : ℝ) (p : V J) : value (flat c) p = lg c := by simp [value,flat]

lemma input_ok (n : ℕ) (j : J) :
    Tracks n (fun x => x j) (fun _ => coordinate j) := by
  refine ⟨fun p => prices_pos p j, ⟨?_,?_⟩,?_⟩
  · intro p i
    by_cases h : i = j
    · exact ⟨1,by simp [coordinate,h]⟩
    · exact ⟨0,by simp [coordinate,h]⟩
  · intro p q s hs hd
    have le := (hd j).trans (le_mul_of_one_le_left hs (one_le_pow₀
      (by norm_num : (1:ℝ) ≤ 2) (n:=n)))
    simp [le]
  · intro p
    simp [lg,prices,mul_div_cancel_right₀ _ lp.ne']

lemma const_ok (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tracks n (fun _ : V J => c) (fun _ => flat c) := by
  refine ⟨fun _ => hc,⟨fun _ _ => ⟨0,by simp [flat]⟩,?_⟩,?_⟩
  · intro p q s hs _
    simp [show 0 ≤ (2:ℝ)^n*s by positivity]
  · intro p
    simp


structure Compiles (n k : ℕ) (A : Set (Fn J)) (l : Tape (Option J) (V J)) : Prop where
  length : l.length = k
  ord : Ordered l
  bound : ∀ t ∈ l, Regular n t.z
  out : ∀ f ∈ A, ∃ a, Wire l a ∧ Tracks n f a

lemma Compiles.inc (h : Compiles n k A l) (w : Wire l a) (r : Tracks (n+1) f a) :
    Compiles (n+1) k (insert f A) l := by
  refine ⟨h.length,h.ord,fun t ht => (h.bound t ht).up (by omega),
    Set.forall_mem_insert.mpr ⟨⟨a,w,r⟩,?_⟩⟩
  intro u hu
  obtain ⟨v,hv,pv⟩ := h.out u hu
  exact ⟨v,hv,pv.up⟩

theorem compile (p : Shared J n k A) : ∃ l, Compiles n k A l := by
  induction p with
  | start => exact ⟨[],rfl,.nil,by simp,by simp⟩
  | var _ j ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨l,h.inc (.fixed _) (input_ok _ j)⟩
  | const _ hc ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨l,h.inc (.fixed _) (const_ok _ hc)⟩
  | mul _ u v ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨_,x,hx⟩ := h.out _ u
    obtain ⟨_,y,hy⟩ := h.out _ v
    exact ⟨l,h.inc (x.add y) (hx.mul hy)⟩
  | div _ u v ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨_,x,hx⟩ := h.out _ u
    obtain ⟨_,y,hy⟩ := h.out _ v
    exact ⟨l,h.inc (x.sub y) (hx.div hy)⟩
  | add _ u v ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨a,x,hx⟩ := h.out _ u
    obtain ⟨b,y,hy⟩ := h.out _ v
    let m := maxGate a b
    have grow {z} (w : Wire l z) : Wire (l++[m]) z :=
      w.weaken fun _ hv => List.mem_append_left _ hv
    refine ⟨l++[m],by simp [h.length],.next h.ord (y.sub x),?_,
      Set.forall_mem_insert.mpr ⟨⟨chooseL a b,?_,hx.add hy⟩,?_⟩⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact (h.bound t ht).up (by omega)
      · obtain rfl := List.mem_singleton.mp ht
        exact hx.reg.maxGate_ok hy.reg
    · have h1 : Wire (l++[m]) m.z := .read (by simp)
      have e : m.z + a = chooseL a b := sub_add_cancel _ _
      rw [← e]
      exact h1.add (grow x)
    · intro t ht
      obtain ⟨z,w,r⟩ := h.out _ ht
      exact ⟨z,grow w,r.up⟩
end
end Astra.Finite
