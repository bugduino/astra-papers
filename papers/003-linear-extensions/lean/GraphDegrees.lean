import GraphShape
import Compiler

/-!
Degree accounting for the graph in Gadget. Rows are counted with
multiplicity. A structural freshness condition on upper addresses keeps
their separate roles disjoint. No degree bound is assumed.
-/
namespace Study003.Graph
noncomputable section
open Classical
open Study003.Orders
open Study003.Compiler
variable {U ι : Type}

/-- Count mentions of u in all the row lists. This upper-bounds its degree
even if a row were allowed to mention u more than once. -/
def load (u : U) (rs : Rows U) : ℕ := rs.flatten.count u

def hit (u x : U) : ℕ := if x = u then 1 else 0
def ports (u : U) (A : Ports U) : ℕ := hit u (A false) + hit u (A true)

theorem load_append (u : U) (a b : Rows U) :
    load u (a ++ b) = load u a + load u b := by
  rw [load,load,load,List.flatten_append,List.count_append]

theorem upper_le_load (rs : Rows U) (u : U) :
    (Finset.univ.filter (fun a => Rel rs a u)).card ≤ load u rs := by
  rw [Finset.card_filter]
  refine le_trans (b := ∑ a : Fin rs.length, (rs.get a).count u) ?_ ?_
  · apply Finset.sum_le_sum
    intro a _
    split
    · exact List.count_pos_iff.mpr (by assumption)
    · exact Nat.zero_le _
  · rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
    have he : (List.finRange rs.length).map rs.get = rs := by
      rw [← List.ofFn_eq_map, List.ofFn_get]
    change ((List.finRange rs.length).map ((fun xs : List U => xs.count u) ∘ rs.get)).sum ≤ _
    rw [← List.map_map, he]
    clear he
    induction rs with
    | nil => exact Nat.le_refl _
    | cons xs rs ih =>
      rw [List.map_cons, List.sum_cons, load, List.flatten_cons, List.count_append]
      exact Nat.add_le_add_left ih _

theorem triple_load (u : U) (A B C : Ports U) (d : Bool) (z : Option U) :
    load u (triples A B C d z) =
      2 * ports u A + 2 * ports u B + 2 * ports u C + 4 * (z.toList.count u) := by
  cases d <;>
    simp only [load, triples, tripleRow, List.flatten_cons, List.flatten_nil,
      List.count_append, List.count_cons, List.count_nil, beq_iff_eq,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, ports, hit] <;> omega

theorem six_load (u : U) (A T : Ports U) (b : Bool) (r q : U) :
    load u (sixRows A T b r q) =
      3 * ports u A + 2 * ports u T + 4 * hit u r + 6 * hit u q := by
  cases b <;>
    simp only [load, sixRows, List.flatten_cons, List.flatten_nil, List.count_append,
      List.count_cons, List.count_nil, beq_iff_eq, Bool.not_false, Bool.not_true,
      ports, hit] <;> omega

def Arc.overhead (u : U) (a : Arc U) : ℕ :=
  match a.mode with
  | .L r => 2 * ports u a.third + 4 * hit u r
  | .R q => 4 * ports u a.third + 4 * hit u q
  | .D => 2 * ports u a.third

theorem link_load (u : U) (S : Ports U) (a : Arc U) :
    load u (links S a.dest a.third a.mode) ≤
      4 * ports u S + 4 * ports u a.dest + a.overhead u := by
  obtain ⟨t,B,C⟩ := a
  cases t <;> simp only [links, load_append, triple_load, Arc.overhead, Option.toList_some,
    Option.toList_none, List.count_cons, List.count_nil, beq_iff_eq, hit] <;> omega

def destinations (u : U) (ps : List (Arc U)) : ℕ :=
  (ps.map (fun a => ports u a.dest)).sum

theorem route_load (u : U) (S : Ports U) (ps : List (Arc U)) :
    load u (route S ps) + 4 * ports u (finish S ps) ≤
      4 * ports u S + 8 * destinations u ps + (ps.map (Arc.overhead u)).sum := by
  induction ps generalizing S with
  | nil => simp [route, load, finish, destinations]
  | cons a ps ih =>
    have h := ih a.dest
    have hl := link_load u S a
    simp only [route, finish, load_append, destinations, List.map_cons, List.sum_cons] at h ⊢
    omega

def Cmd.charge (T : ι → Ports U) (u : U) : Cmd U ι → ℕ
  | .entry r q i => 6 * ports u (T i) + 4 * hit u r + 4 * hit u q
  | .aux r q A xs =>
    8 * ports u A + 4 * hit u r + 4 * hit u q +
      (xs.map (fun x => 3 * ports u A + 2 * ports u (T x.var) +
        4 * hit u r + 6 * hit u q)).sum

theorem occ_load (u : U) (T : ι → Ports U) (A : Ports U) (r q : U) (xs : List (Link.Atom ι)) :
    load u (occurrences T A r q xs) =
      (xs.map (fun x => 3 * ports u A + 2 * ports u (T x.var) +
        4 * hit u r + 6 * hit u q)).sum := by
  unfold occurrences
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, load_append, six_load, ih, List.map_cons, List.sum_cons]

theorem overhead_total (u : U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (n : ℕ) (cs : List (Cmd U ι)) :
    ((arcs T s P Z n cs).map (Arc.overhead u)).sum + load u (extras T cs) =
      2 * ports u (T s) + (cs.map (Cmd.charge T u)).sum := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | entry r q i =>
      have he := ih (n+2)
      simp only [arcs, extras, List.map_cons, List.sum_cons, Arc.overhead, Cmd.charge]
      omega
    | aux r q A xs =>
      have he := ih (n+3)
      simp only [arcs, extras, load_append, occ_load, List.map_cons, List.sum_cons,
        Arc.overhead, Cmd.charge]
      omega

def Job.auxSlots (u : U) (j : Job U ι) : ℕ :=
  match j.shape with
  | .one A _ => ports u A
  | .two A B _ _ => ports u A + ports u B
  | .three A B C D _ _ _ => ports u A + ports u B + ports u C + ports u D

def Job.cutSlots (u : U) (j : Job U ι) : ℕ := hit u j.r + hit u j.q

/-- At most 64 mentions of r and 82 of q, 17 per auxiliary entry,
and 12 per variable entry per occurrence. -/
theorem job_charge (u : U) (T : ι → Ports U) (j : Job U ι) (f : U → ℝ) :
    (j.commands.map (Cmd.charge T u)).sum ≤
      64 * hit u j.r + 82 * hit u j.q + 17 * j.auxSlots u +
        12 * ((vars (j.block f)).map (fun i => ports u (T i))).sum := by
  obtain ⟨r,q,shape⟩ := j
  cases shape <;> simp only [Job.commands, Cmd.charge, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Job.auxSlots, Job.block, vars, Link.Atom.neg] <;> omega

theorem jobs_charge (u : U) (T : ι → Ports U) (js : List (Job U ι)) (f : U → ℝ) :
    ((js.flatMap Job.commands).map (Cmd.charge T u)).sum ≤
      82 * (js.map (Job.cutSlots u)).sum + 17 * (js.map (Job.auxSlots u)).sum +
        12 * (((js.map (Job.block f)).flatMap vars).map (fun i => ports u (T i))).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have h := job_charge u T j f
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, Job.cutSlots]
    omega

private theorem sum_count [Fintype ι] (g : ι → ℕ) (xs : List ι) :
    (xs.map g).sum = ∑ i : ι, xs.count i * g i := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq,
      Nat.add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib]
    simp [Nat.add_comm]

def varSlots [Fintype ι] (u : U) (T : ι → Ports U) : ℕ :=
  ∑ i, ports u (T i)

theorem vars_charge [Fintype ι] (u : U) (T : ι → Ports U) (s : ι)
    {bs : List (Link.Block ι)} (hn : Normal bs) :
    2 * ports u (T s) + 12 * ((bs.flatMap vars).map (fun i => ports u (T i))).sum ≤
      38 * varSlots u T := by
  have hs : ports u (T s) ≤ varSlots u T :=
    Finset.single_le_sum (f := fun i => ports u (T i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  have he : ((bs.flatMap vars).map (fun i => ports u (T i))).sum ≤ 3 * varSlots u T := by
    rw [sum_count, varSlots, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hn i).2
  omega

/-- Every address belongs to at most one slot: an endpoint, an intermediate
path entry, a variable entry, an auxiliary entry or a singleton cutoff.
The designated sign is an existing variable, so it has no extra slot. -/
def Fresh [Fintype ι] (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (js : List (Job U ι)) : Prop :=
  ∀ u, ports u S + destinations u (arcs T s P Z 0 (js.flatMap Job.commands)) +
    (js.map (Job.cutSlots u)).sum + (js.map (Job.auxSlots u)).sum + varSlots u T ≤ 1

/-- A stronger accounting inequality includes the optional extra leaf
on either endpoint, with its possible contribution recorded by hit. -/
theorem build_load [Fintype ι] {S : Ports U} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U}
    {Z : Ports U} {js : List (Job U ι)} {f : U → ℝ}
    (hf : Fresh S T s P Z js) (hn : Normal (js.map (Job.block f))) (u : U) (b : Bool) :
    load u (build S T s P Z js) + hit u (Z b) ≤ 82 := by
  have h₁ := hf u
  have h₂ := route_load u S (arcs T s P Z 0 (js.flatMap Job.commands))
  rw [finish_arcs] at h₂
  have h₃ := overhead_total u T s P Z 0 (js.flatMap Job.commands)
  have h₄ := jobs_charge u T js f
  have h₅ := vars_charge u T s hn
  have hi : hit u (S true) ≤ ports u S := Nat.le_add_left _ _
  have hz : hit u (Z b) ≤ ports u Z := by
    cases b
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have h₆ (ps : List (Arc U)) : load u (pathRows S ps) = hit u (S true) + load u (route S ps) := by
    simp [load,pathRows,List.count_cons,hit,Nat.add_comm]
  simp only [build, load_append, h₆]
  omega

theorem upper_degree [Fintype ι] {S : Ports U} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U}
    {Z : Ports U} {js : List (Job U ι)} {f : U → ℝ}
    (hf : Fresh S T s P Z js) (hn : Normal (js.map (Job.block f))) (u : U) :
    (Finset.univ.filter (fun a => Rel (build S T s P Z js) a u)).card ≤ 82 := by
  have h := build_load hf hn u false
  exact (upper_le_load _ _).trans (by omega)

theorem augmented_upper_degree [Fintype ι] {S : Ports U} {T : ι → Ports U} {s : ι}
    {P : ℕ → Ports U} {Z : Ports U} {js : List (Job U ι)} {f : U → ℝ}
    (hf : Fresh S T s P Z js) (hn : Normal (js.map (Job.block f))) (u : U) (b : Bool) :
    (Finset.univ.filter (fun a => augmented (Rel (build S T s P Z js)) (Z b) a u)).card ≤ 82 := by
  let rs := build S T s P Z js
  have he : (Finset.univ.filter (fun a => augmented (Rel rs) (Z b) a u)).card =
      hit u (Z b) + (Finset.univ.filter (fun a => Rel rs a u)).card := by
    rw [Finset.card_filter, Fintype.sum_option, Finset.card_filter]
    simp only [augmented,hit]
  rw [he, Nat.add_comm]
  exact (Nat.add_le_add_right (upper_le_load _ _) _).trans (build_load hf hn u b)

theorem augmented_lower_degree [Fintype U] {rs : Rows U} (h : Short rs) (v : U)
    (i : Option (Fin rs.length)) :
    (Finset.univ.filter (augmented (Rel rs) v i)).card ≤ 4 := by
  cases i with
  | none =>
    have he : Finset.univ.filter (augmented (Rel rs) v none) = {v} := by
      ext w
      simp [augmented,eq_comm]
    rw [he,Finset.card_singleton]
    decide
  | some a => exact lower_degree h a

theorem upper_size [Fintype U] {rs : Rows U} (hs : Short rs)
    (hc : ∀ u, ∃ i, Rel rs i u) : Fintype.card U ≤ 4 * rs.length := by
  have he : Finset.univ ⊆ rs.flatten.toFinset := by
    intro u _
    obtain ⟨i,hi⟩ := hc u
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨rs.get i,rs.get_mem i,hi⟩)
  have he' : rs.flatten.length ≤ 4 * rs.length := by
    clear he hc
    induction rs with
    | nil => simp
    | cons xs rs ih =>
      obtain ⟨hx,hr⟩ := List.forall_mem_cons.mp hs
      rw [List.flatten_cons,List.length_append,List.length_cons]
      have ht := ih hr
      omega
  rw [← Finset.card_univ]
  exact (Finset.card_le_card he).trans (rs.flatten.toFinset_card_le.trans he')

theorem order_size [Fintype U] {S : Ports U} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U}
    {Z : Ports U} {js : List (Job U ι)}
    (h : Exhaustive S (arcs T s P Z 0 (js.flatMap Job.commands))) :
    Fintype.card (Fin (build S T s P Z js).length ⊕ U) ≤ 25 + 770 * js.length := by
  rw [Fintype.card_sum,Fintype.card_fin]
  have hu := upper_size (short_build S T s P Z js) (build_covered h)
  have hl := size_bound S T s P Z js
  omega

#print axioms Study003.Graph.build_load
#print axioms Study003.Graph.upper_degree
#print axioms Study003.Graph.augmented_upper_degree
#print axioms Study003.Graph.augmented_lower_degree
#print axioms Study003.Graph.order_size

end
end Study003.Graph
