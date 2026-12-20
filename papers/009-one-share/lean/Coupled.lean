import Tilt

/-! A shared circuit is evaluated in parallel over positive reals and
over the max, sum, difference operations. A wire retains both outputs. -/
namespace Astra.Share
noncomputable section
open Classical Finset Real

inductive Program (I : Type) : Set (Fn I × Fn I) → Prop
  | start : Program I ∅
  | input {A} : Program I A → (i : I) → Program I (insert (fun x => x i, fun x => x i) A)
  | const {A} : Program I A → (c : ℝ) → 0 < c → Program I (insert (fun _ => c,0) A)
  | mul {A f a g b} : Program I A → (f,a) ∈ A → (g,b) ∈ A →
      Program I (insert (f*g,a+b) A)
  | div {A f a g b} : Program I A → (f,a) ∈ A → (g,b) ∈ A →
      Program I (insert (f/g,a-b) A)
  | add {A f a g b} : Program I A → (f,a) ∈ A → (g,b) ∈ A →
      Program I (insert (f+g,high a b) A)

variable {I : Type} {f a g b : Fn I}

def Stable (a : Fn I) :=
  ∀ C : ℝ, ∃ D : ℝ, ∀ x z, Small z C → |a (x+z) - a x| ≤ D

structure Tracks (f a : Fn I) : Prop where
  pos : ∀ x, 0 < f (zoom x)
  bounded : ∃ B, close (logs f) a B
  hom : ∀ x (t : ℝ), 0 ≤ t → a (t • x) = t * a x
  stable : Stable a

lemma Tracks.mul (ha : Tracks f a) (hb : Tracks g b) : Tracks (f*g) (a+b) := by
  refine ⟨fun x => mul_pos (ha.pos x) (hb.pos x),?_,?_,?_⟩
  · obtain ⟨A,hA⟩ := ha.bounded
    obtain ⟨B,hB⟩ := hb.bounded
    refine ⟨A+B,fun x => ?_⟩
    rw [logs,Pi.mul_apply,log_mul (ha.pos x).ne' (hb.pos x).ne',Pi.add_apply,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hA x) (hB x))
  · intro x t ht
    simp [ha.hom x t ht,hb.hom x t ht,mul_add]
  · intro C
    obtain ⟨A,hA⟩ := ha.stable C
    obtain ⟨B,hB⟩ := hb.stable C
    refine ⟨A+B,fun x z hz => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hA x z hz) (hB x z hz))

lemma Tracks.div (ha : Tracks f a) (hb : Tracks g b) : Tracks (f/g) (a-b) := by
  refine ⟨fun x => div_pos (ha.pos x) (hb.pos x),?_,?_,?_⟩
  · obtain ⟨A,hA⟩ := ha.bounded
    obtain ⟨B,hB⟩ := hb.bounded
    refine ⟨A+B,fun x => ?_⟩
    rw [logs,Pi.div_apply,log_div (ha.pos x).ne' (hb.pos x).ne',Pi.sub_apply,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hA x) (hB x))
  · intro x t ht
    simp [ha.hom x t ht,hb.hom x t ht,mul_sub]
  · intro C
    obtain ⟨A,hA⟩ := ha.stable C
    obtain ⟨B,hB⟩ := hb.stable C
    refine ⟨A+B,fun x z hz => ?_⟩
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hA x z hz) (hB x z hz))

lemma Tracks.add (ha : Tracks f a) (hb : Tracks g b) : Tracks (f+g) (high a b) := by
  refine ⟨fun x => add_pos (ha.pos x) (hb.pos x),?_,?_,?_⟩
  · obtain ⟨A,hA⟩ := ha.bounded
    obtain ⟨B,hB⟩ := hb.bounded
    refine ⟨log 2 + max A B,fun x => ?_⟩
    exact (abs_sub_le _ (max (logs f x) (logs g x)) _).trans
      (add_le_add (log_pair (ha.pos x) (hb.pos x))
        ((abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (hA x) (hB x))))
  · intro x t ht
    simp [high,ha.hom x t ht,hb.hom x t ht,mul_max_of_nonneg _ _ ht]
  · intro C
    obtain ⟨A,hA⟩ := ha.stable C
    obtain ⟨B,hB⟩ := hb.stable C
    exact ⟨max A B,fun x z hz => (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le_max (hA x z hz) (hB x z hz))⟩

theorem Program.tracks {A} (p : Program I A) : ∀ w ∈ A, Tracks w.1 w.2 := by
  induction p with
  | start => simp
  | input _ i ih =>
    refine Set.forall_mem_insert.mpr ⟨?_,ih⟩
    exact ⟨fun _ => exp_pos _,⟨0,fun _ => by simp [logs,zoom]⟩,
      fun _ _ _ => rfl,fun C => ⟨C,fun x z hz => by simpa using hz i⟩⟩
  | const _ c hc ih =>
    refine Set.forall_mem_insert.mpr ⟨?_,ih⟩
    exact ⟨fun _ => hc,⟨|log c|,fun _ => by simp [logs]⟩,
      fun _ _ _ => by simp,fun _ => ⟨0,fun _ _ _ => by simp⟩⟩
  | mul _ h k ih => exact Set.forall_mem_insert.mpr ⟨(ih _ h).mul (ih _ k),ih⟩
  | div _ h k ih => exact Set.forall_mem_insert.mpr ⟨(ih _ h).div (ih _ k),ih⟩
  | add _ h k ih => exact Set.forall_mem_insert.mpr ⟨(ih _ h).add (ih _ k),ih⟩

end
end Astra.Share
