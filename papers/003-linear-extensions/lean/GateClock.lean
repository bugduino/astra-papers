import GateRemap

/-! Indexed access to unrolled plans. Each repeated transition
consults only the outputs of the preceding layer. -/
namespace Study003.Stacks.Layout.Gate
open Fast Compiler
variable {A B : Type} [Size A] [Wire A] [Size B] [Wire B] {r a b : A → ℕ → ℕ}
  {p q : A → List Code} {i j t : A → ℕ}

abbrev MapFast (r : A → ℕ → ℕ) := Fast (fun z : A × ℕ => r z.1 z.2)

omit [Wire A] [Wire B] in
theorem map_pull {f : B → A} (h : MapFast r) (g : Fast f) : MapFast (fun x => r (f x)) :=
  (g.par same).trans h

theorem fast_lift (h : MapFast r) (hu : Fast i) (hv : Fast j) :
    Fast (fun x => liftAt (r x) (i x) (j x)) := by
  have K := (same.pair (hv.minus hu)).trans h
  exact ((hv.lt hu).cond hv (K.plus hu)).cast fun _ => by simp [liftAt]

theorem fast_adjust {u : A → Code} (h : MapFast r) (hi : Fast i) (hu : Fast u) :
    Fast (fun x => adjust (r x) (i x) (u x)) := by
  have c := hu.trans first
  have v := hu.trans second
  have w := v.trans second
  have R := fast_lift h hi (w.trans first)
  have S := fast_lift h hi (w.trans second)
  have tail := R.pair ((c.eq (const (lit 1))).cond (const zero) S)
  apply ((c.eq (const zero)).cond hu (c.pair ((v.trans first).pair tail))).cast
  intro x
  simp [adjust]

theorem reindex (h : MapFast r) (g : Codes q) : Codes (fun x => remap (r x) 0 (q x)) := by
  refine ⟨g.len.cast (fun _ => (remap_len ..).symm),?_⟩
  have U : Fast (fun z : A × ℕ => (q z.1)[z.2]?.getD blank) := g.get
  apply (fast_adjust (map_pull h first) ((const zero).plus second) U).cast
  exact fun _ => (remap_get ..).symm

theorem fast_port (ha : MapFast a) (hb : MapFast b) (hi : Fast i) :
    MapFast (fun x => port (a x) (b x) (i x)) := by
  apply (((first.trans hi).trans empty).cond ha hb).cast
  rintro ⟨x,n⟩
  by_cases e : i x = 0 <;> simp [port,e]

theorem fast_clock (hp : Codes p) (hq : Codes q) (ha : MapFast a) (hb : MapFast b) (ht : Fast t) :
    Codes (fun x => clockOps (p x) (q x) (a x) (b x) (t x)) := by
  have K : MapFast (fun z : A × ℕ => port (a z.1) (b z.1) z.2) :=
    fast_port (map_pull ha first) (map_pull hb first) second
  exact hp.append (Series.collect (f:=fun x j => remap (port (a x) (b x) j) 0 (q x))
    ht initCode (reindex K (hq.pull first)))

variable {n m : A → ℕ}

structure Ready (p : ∀ x, Plan (n x) (m x)) : Prop where
  gates : Codes (fun x => ops (p x).circuit)
  read : ∃ r : A → ℕ → ℕ, MapFast r ∧ ∀ x i, ((p x).read i).val = r x i.val

theorem timed {p : ∀ x, Plan (n x) (m x)} {q : ∀ x, Plan (m x) (m x)}
    (hp : Ready p) (hq : Ready q) (ht : Fast t)
    (fresh : ∀ x i, ((q x).read i).val < (ops (q x).circuit).length) :
    Ready (fun x => clock (p x) (q x) (t x)) := by
  obtain ⟨a,ha,ea⟩ := hp.read
  obtain ⟨b,hb,eb⟩ := hq.read
  have H (x : A) := clock_eq (p x) (q x) _ _ (ea x) (eb x) (fresh x) (t x)
  exact ⟨(fast_clock hp.gates hq.gates ha hb ht).cast (fun x => (H x).1.symm),
    _,fast_port ha hb ht,fun x => (H x).2⟩

#print axioms timed

end Study003.Stacks.Layout.Gate
