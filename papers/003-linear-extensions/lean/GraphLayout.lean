import GraphDegrees

/-! A complete allocation uses every upper address once. Under normalization
this implies the address coverage condition used in the connectivity proof. -/
namespace Study003.Graph
noncomputable section
open Classical
open Study003.Compiler
variable {U ι : Type}

/-- Allocation counts address slots, before any edges are created. -/
def Complete [Fintype ι] (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (js : List (Job U ι)) : Prop :=
  ∀ u, ports u S + destinations u (arcs T s P Z 0 (js.flatMap Job.commands)) +
    (js.map (Job.cutSlots u)).sum + (js.map (Job.auxSlots u)).sum + varSlots u T = 1

theorem Complete.fresh [Fintype ι] {S : Ports U} {T : ι → Ports U} {s : ι}
    {P : ℕ → Ports U} {Z : Ports U} {js : List (Job U ι)} (h : Complete S T s P Z js) :
    Fresh S T s P Z js := fun u => (h u).le

private def Miss (u : U) (T : ι → Ports U) : Cmd U ι → Prop
  | .entry r q i => r ≠ u ∧ q ≠ u ∧ ports u (T i) = 0
  | .aux r q A _ => r ≠ u ∧ q ≠ u ∧ ports u A = 0

private def Avoid (u : U) (a : Arc U) : Prop :=
  ports u a.dest = 0 ∧ ports u a.third = 0 ∧ ¬a.mode.has u

private theorem misses {u : U} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U}
    {Z : Ports U} {n : ℕ} {cs : List (Cmd U ι)}
    (h : ∀ a ∈ arcs T s P Z n cs, Avoid u a) : ∀ c ∈ cs, Miss u T c := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    rw [List.forall_mem_cons]
    cases c with
    | entry r q i =>
      simp only [arcs, List.forall_mem_cons] at h
      exact ⟨⟨h.1.2.2,h.2.1.2.2,h.1.2.1⟩,ih h.2.2⟩
    | aux r q A xs =>
      simp only [arcs, List.forall_mem_cons] at h
      exact ⟨⟨h.1.2.2,h.2.1.2.2,h.1.2.1⟩,ih h.2.2.2⟩

private theorem job_miss {u : U} {T : ι → Ports U} {j : Job U ι} (f : U → ℝ)
    (h : ∀ c ∈ j.commands, Miss u T c) :
    j.cutSlots u = 0 ∧ j.auxSlots u = 0 ∧ ∀ i ∈ vars (j.block f), ports u (T i) = 0 := by
  obtain ⟨r,q,shape⟩ := j
  cases shape <;> simp only [Job.commands,List.forall_mem_cons,Miss] at h
  · obtain ⟨⟨hr,hq,hx⟩,⟨_,_,ha⟩,_⟩ := h
    simp [Job.cutSlots, Job.auxSlots, hit, hr,hq,hx,ha,vars,Job.block]
  · obtain ⟨⟨hr,hq,hx⟩,⟨_,_,hy⟩,⟨_,_,ha⟩,⟨_,_,hb⟩,_⟩ := h
    simp [Job.cutSlots,Job.auxSlots,hit,hr,hq,hx,hy,ha,hb,vars,Job.block]
  · obtain ⟨⟨hr,hq,hx⟩,⟨_,_,hy⟩,⟨_,_,hz⟩,⟨_,_,ha⟩,⟨_,_,hb⟩,⟨_,_,hc⟩,⟨_,_,hd⟩,_⟩ := h
    simp [Job.cutSlots,Job.auxSlots,hit,hr,hq,hx,hy,hz,ha,hb,hc,hd,vars,Job.block]

private theorem zero_sum {α : Type} {xs : List α} {g : α → ℕ} (h : ∀ x ∈ xs, g x = 0) :
    (xs.map g).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hr⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.sum_cons,hx,ih hr]

private theorem miss_ports {A : Ports U} {u : U} (h : ¬∃ i, A i = u) : ports u A = 0 := by
  simp [ports,hit,not_exists.mp h]

theorem Complete.exhaustive [Fintype ι] {S : Ports U} {T : ι → Ports U} {s : ι}
    {P : ℕ → Ports U} {Z : Ports U} {js : List (Job U ι)} {f : U → ℝ}
    (h : Complete S T s P Z js) (hn : Normal (js.map (Job.block f))) :
    Exhaustive S (arcs T s P Z 0 (js.flatMap Job.commands)) := by
  intro u
  by_contra hu
  obtain ⟨hs,ha⟩ := not_or.mp hu
  have hm : ∀ a ∈ arcs T s P Z 0 (js.flatMap Job.commands), Avoid u a := by
    intro a hc
    have hh := fun h' => ha ⟨a,hc,h'⟩
    exact ⟨miss_ports (fun e => hh (.inl e)),miss_ports (fun e => hh (.inr (.inl e))),
      fun e => hh (.inr (.inr e))⟩
  have hd : destinations u (arcs T s P Z 0 (js.flatMap Job.commands)) = 0 :=
    zero_sum (fun a ha => (hm a ha).1)
  have hj (j : Job U ι) (hj : j ∈ js) :=
    job_miss (u := u) (T := T) (j := j) f fun c hc =>
      misses hm c (List.mem_flatMap.mpr ⟨j,hj,hc⟩)
  have hcut : (js.map (Job.cutSlots u)).sum = 0 := zero_sum fun j h' => (hj j h').1
  have haux : (js.map (Job.auxSlots u)).sum = 0 := zero_sum fun j h' => (hj j h').2.1
  have hv : varSlots u T = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : i ∈ (js.map (Job.block f)).flatMap vars := List.count_pos_iff.mp (hn i).1
    obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp hi
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hb
    exact (hj j hj').2.2 i hv
  have he := h u
  rw [miss_ports hs,hd,hcut,haux,hv] at he
  contradiction

#print axioms Study003.Graph.Complete.exhaustive

end
end Study003.Graph
