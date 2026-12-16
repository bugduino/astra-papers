import PairWalk

/-! A right-nested join evaluates every child left to right, then
emits the combining gates right to left. The saved addresses are
pushed onto a stack in the first traversal. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct
namespace Join
variable {m : ℕ} {A : Type}

def push (g : A → Write m) (z : Bank m × List ℕ) (u : A) :=
  let v := g u z.1
  (v.1,v.2::z.2)

def close (b : Bool) (z : Bank m × ℕ) (i : ℕ) :=
  Direct.binary b (Direct.use i) (Direct.use z.2) z.1

theorem equation (b : Bool) (g : A → Write m) (l : List A) (s : Bank m) (r : List ℕ) :
    let z := l.foldl (push g) (s,r)
    z.2.foldl (close b) (constant (!b) z.1) = r.foldl (close b) (many b g l s) := by
  induction l generalizing s r with
  | nil => rfl
  | cons x xs ih =>
    exact ih (g x s).1 ((g x s).2::r)

theorem grow {A T : Type} (f : Bank m × T → A → Bank m × T)
    (h : ∀ s x, s.1.length ≤ (f s x).1.length)
    {p l : List A} (q : p <+: l) (s : Bank m × T) :
    (p.foldl f s).1.length ≤ (l.foldl f s).1.length := by
  obtain ⟨u,rfl⟩ := q
  rw [List.foldl_append]
  suffices H : ∀ z, z.1.length ≤ (u.foldl f z).1.length from H _
  induction u with
  | nil => intro; exact le_rfl
  | cons x xs ih => exact fun z => (h z x).trans (ih _)

theorem length (f : A → Write m) (l : List A) (s : Bank m × List ℕ) :
    (l.foldl (push f) s).2.length = l.length + s.2.length := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [push,List.length_cons]
    omega

theorem before (b : Bool) (g : A → Write m) (l : List A) (s : Bank m) :
    let z := l.foldl (push g) (s,[])
    (constant (!b) z.1).1.length ≤ (many b g l s).1.length := by
  let z := l.foldl (push g) (s,[])
  have H := grow (close (m:=m) b) (fun _ _ => Nat.le_succ _) (show [] <+: z.2 from List.nil_prefix)
    (constant (!b) z.1)
  have he : z.2.foldl (close b) (constant (!b) z.1) = many b g l s := equation b g l s []
  rw [he] at H
  exact H

theorem rise (b : Bool) (g : A → Write m) (l : List A) (h : ∀ x ∈ l, Rising (g x)) :
    Rising (many b g l) := by
  induction l with
  | nil => exact fun _ => Nat.le_succ _
  | cons x xs ih =>
    exact fun s => (h x (by simp) s).trans
      ((ih (fun y hy => h y (by simp [hy])) _).trans (Nat.le_succ _))

theorem initial_le (b : Bool) (g : A → Write m) (l : List A) (h : ∀ x ∈ l, Rising (g x))
    (p : List A) (le : p <+: l) (s : Bank m) :
    (p.foldl (push g) (s,[])).1.length ≤ (many b g l s).1.length := by
  obtain ⟨r,rfl⟩ := le
  have E := before b g (p++r) s
  rw [List.foldl_append] at E
  let z := p.foldl (push g) (s,[])
  have H : ∀ v : Bank m × List ℕ, v.1.length ≤ (r.foldl (push g) v).1.length := by
    have H (x) (hx : x ∈ r) := h x (List.mem_append_right _ hx)
    clear h E
    induction r with
    | nil => exact fun _ => le_rfl
    | cons x xs ih =>
      exact fun v => (H x (by simp) v.1).trans
        (ih (fun y hy => H y (by simp [hy])) (push g v x))
  exact (H z).trans ((Nat.le_succ _).trans E)
end Join

end Hazard.Machine
