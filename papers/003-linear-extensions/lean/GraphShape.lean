import Gadget

/-! Structure of the actual two-level order, including lower degrees,
nonempty levels, coverage of upper labels and undirected connectivity. -/
namespace Study003.Graph
noncomputable section
open Classical
open Study003.Orders
open Relation

variable {U ι : Type}

def Short (rs : Rows U) : Prop := ∀ xs ∈ rs, 1 ≤ xs.length ∧ xs.length ≤ 4

theorem Short.append {a b : Rows U} (ha : Short a) (hb : Short b) : Short (a ++ b) :=
  List.forall_mem_append.mpr ⟨ha,hb⟩

theorem short_triples (A B C : Ports U) (d : Bool) (z : Option U) :
    Short (triples A B C d z) := by
  cases z <;> simp [Short, triples, tripleRow]

theorem short_links (A B C : Ports U) (t : Mode U) : Short (links A B C t) := by
  cases t with
  | L r => exact short_triples A B C _ _
  | R q => exact (short_triples A B C _ _).append (short_triples A B C _ _)
  | D => exact short_triples A B C _ _

theorem short_six (A T : Ports U) (b : Bool) (r q : U) : Short (sixRows A T b r q) := by
  simp [Short,sixRows]

theorem short_route (A : Ports U) (ps : List (Arc U)) : Short (route A ps) := by
  induction ps generalizing A with
  | nil => simp [Short, route]
  | cons p ps ih => exact (short_links A p.dest p.third p.mode).append (ih p.dest)

theorem short_extras (T : ι → Ports U) (cs : List (Cmd U ι)) : Short (extras T cs) := by
  induction cs with
  | nil => simp [Short,extras]
  | cons c cs ih =>
    cases c with
    | entry => exact ih
    | aux r q A xs =>
      apply Short.append _ ih
      intro zs hz
      obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hz
      exact short_six A (T x.var) x.positive r q zs hx

theorem short_build (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (js : List (Job U ι)) : Short (build S T s P Z js) := by
  apply Short.append _ (short_extras T _)
  exact List.forall_mem_cons.mpr ⟨by simp, short_route S _⟩

theorem lower_degree [Fintype U] {rs : Rows U} (h : Short rs) (i : Fin rs.length) :
    (Finset.univ.filter (Rel rs i)).card ≤ 4 := by
  have he : Finset.univ.filter (Rel rs i) = (rs.get i).toFinset := by
    ext x
    simp [Rel]
  rw [he]
  exact (rs.get i).toFinset_card_le.trans (h _ (rs.get_mem i)).2

/-- No strict chain of length three. All strict relations are covers. -/
theorem no_three {L : Type} (E : L → U → Prop) (x y z : L ⊕ U) :
    ¬ (twoLevels E x y ∧ twoLevels E y z) := by
  cases y <;> cases x <;> cases z <;> simp [twoLevels]

theorem exact_height (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (js : List (Job U ι)) :
    let E := Rel (build S T s P Z js)
    (∃ x y, twoLevels E x y) ∧ (∀ x y z, ¬ (twoLevels E x y ∧ twoLevels E y z)) := by
  refine ⟨?_,no_three _⟩
  let i : Fin (build S T s P Z js).length := ⟨0, by simp [build,pathRows]⟩
  exact ⟨.inl i,.inr (S true),List.mem_cons_self⟩

/-- A list of names is exhaustive if every upper vertex is one of the
starting pair, destinations, third-pair entries or cap names. -/
def Mode.has (u : U) : Mode U → Prop
  | .L r => r = u
  | .R q => q = u
  | .D => False

def Exhaustive (S : Ports U) (ps : List (Arc U)) : Prop :=
  ∀ u, (∃ i, S i = u) ∨ ∃ a ∈ ps,
    (∃ i, a.dest i = u) ∨ (∃ i, a.third i = u) ∨ a.mode.has u

/-- A property propagates along two incidence edges sharing a lower vertex. -/
def Stable (rs : Rows U) (p : U → Prop) : Prop :=
  ∀ xs ∈ rs, ∀ u ∈ xs, p u → ∀ v ∈ xs, p v

theorem Stable.sub {p : U → Prop} {rs ss : Rows U} (h : Stable rs p) (e : ss ⊆ rs) :
    Stable ss p := fun xs hx => h xs (e hx)

private theorem row_mem (A B C : Ports U) (d i j : Bool) (z : Option U) :
    tripleRow A B C d i j z ∈ triples A B C d z := by
  cases i <;> cases j <;> simp [triples]

private theorem spread {A B C : Ports U} {d : Bool} {z : Option U} {p : U → Prop}
    (h : Stable (triples A B C d z) p) (ha : p (A false)) :
    (∀ i, p (A i)) ∧ (∀ j, p (B j)) ∧ (∀ k, p (C k)) ∧ (∀ x ∈ z, p x) := by
  have hb (j : Bool) : p (B j) :=
    h _ (row_mem A B C d false j z) _ List.mem_cons_self ha _
      (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨?_,hb,?_,?_⟩
  · intro i
    exact h _ (row_mem A B C d i false z) _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (hb false) _ List.mem_cons_self
  · intro k
    apply h _ (row_mem A B C d false (k ^^ d) z) _ List.mem_cons_self ha
    cases k <;> cases d <;> simp [tripleRow]
  · intro x hx
    apply h _ (row_mem A B C d false false z) _ List.mem_cons_self ha
    cases z with
    | none => cases hx
    | some a =>
      have e : a = x := Option.some.inj hx
      simp [tripleRow,e]

private theorem spread_link {A B C : Ports U} {t : Mode U} {p : U → Prop}
    (h : Stable (links A B C t) p) (ha : p (A false)) :
    (∀ i, p (A i)) ∧ (∀ j, p (B j)) ∧ (∀ k, p (C k)) ∧ (∀ x, t.has x → p x) := by
  cases t with
  | L r =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := spread h ha
    exact ⟨h₁,h₂,h₃,fun x hx => h₄ x (congrArg some hx)⟩
  | R q =>
    rw [links] at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := spread (h.sub (List.subset_append_right ..)) ha
    exact ⟨h₁,h₂,h₃,fun x hx => h₄ x (congrArg some hx)⟩
  | D =>
    obtain ⟨h₁,h₂,h₃,_⟩ := spread h ha
    exact ⟨h₁,h₂,h₃,fun _ hx => False.elim hx⟩

private theorem spread_route {A : Ports U} {ps : List (Arc U)} {p : U → Prop}
    (h : Stable (route A ps) p) (ha : p (A false)) :
    ∀ a ∈ ps, (∀ j, p (a.dest j)) ∧ (∀ k, p (a.third k)) ∧ (∀ x, a.mode.has x → p x) := by
  induction ps generalizing A with
  | nil => simp
  | cons a ps ih =>
    rw [route] at h
    obtain ⟨_,hd,ht,hz⟩ := spread_link (h.sub (List.subset_append_left ..)) ha
    exact List.forall_mem_cons.mpr
      ⟨⟨hd,ht,hz⟩, ih (h.sub (List.subset_append_right ..)) (hd false)⟩

theorem reach_all {S : Ports U} {ps : List (Arc U)} {extra : Rows U} {p : U → Prop}
    (hn : ps ≠ []) (hh : Exhaustive S ps) (h : Stable (pathRows S ps ++ extra) p)
    (hs : p (S true)) : ∀ u, p u := by
  have hr : Stable (route S ps) p :=
    h.sub (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _))
      (List.subset_append_left _ _))
  have hs' (i : Bool) : p (S i) := by
    cases ps with
    | nil => contradiction
    | cons a rest =>
      rw [route] at hr
      have hh' := hr.sub (List.subset_append_left ..)
      have hr' : ∃ z, Stable (triples S a.dest a.third true z) p := by
        cases e : a.mode with
        | L r => rw [e] at hh'; exact ⟨some r,hh'⟩
        | R q => rw [e,links] at hh'; exact ⟨none,hh'.sub (List.subset_append_left ..)⟩
        | D => rw [e] at hh'; exact ⟨none,hh'⟩
      obtain ⟨z,hz⟩ := hr'
      have hd : p (a.dest false) :=
        hz _ (row_mem S a.dest a.third true true false z) _ List.mem_cons_self hs _
          (List.mem_cons_of_mem _ List.mem_cons_self)
      exact hz _ (row_mem S a.dest a.third true i false z) _
        (List.mem_cons_of_mem _ List.mem_cons_self) hd _ List.mem_cons_self
  intro u
  rcases hh u with ⟨i,rfl⟩ | ⟨a,ha,hu⟩
  · exact hs' i
  obtain ⟨hd,ht,hz⟩ := spread_route hr (hs' false) a ha
  rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩ | hcap
  · exact hd i
  · exact ht i
  · exact hz u hcap

theorem covered {S : Ports U} {ps : List (Arc U)} (extra : Rows U)
    (hn : ps ≠ []) (hh : Exhaustive S ps) :
    ∀ u, ∃ i, Rel (pathRows S ps ++ extra) i u := by
  refine reach_all (extra := extra) (p := fun u => ∃ i, Rel (pathRows S ps ++ extra) i u) hn hh ?_ ?_
  · intro xs hx _ _ _ v hv
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hx
    exact ⟨a, by rw [Rel,ha]; exact hv⟩
  · exact ⟨⟨0,by simp [pathRows]⟩, List.mem_cons_self⟩

/-- Connectivity uses the equivalence closure of strict edges. No edge
can skip a level, so this is connectivity of the undirected cover graph. -/
theorem connected {S : Ports U} {ps : List (Arc U)} {extra : Rows U}
    (hn : ps ≠ []) (hh : Exhaustive S ps) (hs : Short (pathRows S ps ++ extra)) :
    ∀ x y, EqvGen (twoLevels (Rel (pathRows S ps ++ extra))) x y := by
  let rs := pathRows S ps ++ extra
  let R := twoLevels (Rel rs)
  let root : Fin rs.length ⊕ U := .inr (S true)
  have hall : ∀ u, EqvGen R root (.inr u) := by
    refine reach_all (extra := extra) (p := fun u => EqvGen R root (.inr u)) hn hh ?_ (.refl root)
    intro xs hx u hu hpu v hv
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hx
    have hu' : Rel rs a u := by rw [Rel,ha]; exact hu
    have hv' : Rel rs a v := by rw [Rel,ha]; exact hv
    have eu : EqvGen R (.inl a) (.inr u) := EqvGen.rel _ _ hu'
    have ev : EqvGen R (.inl a) (.inr v) := EqvGen.rel _ _ hv'
    exact EqvGen.trans _ _ _ hpu (EqvGen.trans _ _ _ (EqvGen.symm _ _ eu) ev)
  have allv (x : Fin rs.length ⊕ U) : EqvGen R root x := by
    cases x with
    | inr u => exact hall u
    | inl a =>
      have hp : 0 < (rs.get a).length := (hs _ (rs.get_mem a)).1
      let i : Fin (rs.get a).length := ⟨0,hp⟩
      have he : R (.inl a) (.inr ((rs.get a).get i)) := (rs.get a).get_mem i
      exact .trans _ _ _ (hall _) (.symm _ _ (.rel _ _ he))
  exact fun x y => .trans _ root _ (.symm _ _ (allv x)) (allv y)

theorem arcs_nonempty (T : ι → Ports U) (s : ι) (P : ℕ → Ports U) (Z : Ports U)
    (n : ℕ) (cs : List (Cmd U ι)) : arcs T s P Z n cs ≠ [] := by
  cases cs with
  | nil => simp [arcs]
  | cons c cs => cases c <;> simp [arcs]

theorem build_connected {S : Ports U} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U}
    {Z : Ports U} {js : List (Job U ι)}
    (h : Exhaustive S (arcs T s P Z 0 (js.flatMap Job.commands))) :
    ∀ x y, EqvGen (twoLevels (Rel (build S T s P Z js))) x y :=
  connected (arcs_nonempty _ _ _ _ _ _) h (short_build S T s P Z js)

theorem build_covered {S : Ports U} {T : ι → Ports U} {s : ι} {P : ℕ → Ports U}
    {Z : Ports U} {js : List (Job U ι)}
    (h : Exhaustive S (arcs T s P Z 0 (js.flatMap Job.commands))) :
    ∀ u, ∃ a, Rel (build S T s P Z js) a u :=
  covered _ (arcs_nonempty _ _ _ _ _ _) h

def Cmd.cost : Cmd U ι → ℕ
  | .entry _ _ _ => 12
  | .aux _ _ _ xs => 16 + 6 * xs.length

private theorem occ_length (T : ι → Ports U) (A : Ports U) (r q : U) (xs : List (Link.Atom ι)) :
    (occurrences T A r q xs).length = 6 * xs.length := by
  unfold occurrences
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have he : (sixRows A (T x.var) x.positive r q).length = 6 := rfl
    omega

private theorem route_cost (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (n : ℕ) (cs : List (Cmd U ι)) :
    (route S (arcs T s P Z n cs)).length + (extras T cs).length =
      4 + (cs.map Cmd.cost).sum := by
  induction cs generalizing n S with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | entry r q i =>
      have he := ih (P (n+1)) (n+2)
      simp only [arcs, route, List.length_append, extras, List.map_cons, List.sum_cons, Cmd.cost]
      have h₁ : (links S (P n) (T i) (.L r)).length = 4 := rfl
      have h₂ : (links (P n) (P (n+1)) (T i) (.R q)).length = 8 := rfl
      omega
    | aux r q A xs =>
      have he := ih (P (n+2)) (n+3)
      simp only [arcs, route, extras, List.length_append, occ_length, List.map_cons,
        List.sum_cons, Cmd.cost]
      have h₁ : (links S (P n) A (.L r)).length = 4 := rfl
      have h₂ : (links (P n) (P (n+1)) A (.R q)).length = 8 := rfl
      have h₃ : (links (P (n+1)) (P (n+2)) A .D).length = 4 := rfl
      omega

theorem job_cost (j : Job U ι) : (j.commands.map Cmd.cost).sum ≤ 154 := by
  obtain ⟨r,q,shape⟩ := j
  cases shape <;> simp [Job.commands,Cmd.cost]

theorem size_bound (S : Ports U) (T : ι → Ports U) (s : ι) (P : ℕ → Ports U)
    (Z : Ports U) (js : List (Job U ι)) :
    (build S T s P Z js).length ≤ 5 + 154 * js.length := by
  have hc : ((js.flatMap Job.commands).map Cmd.cost).sum ≤ 154 * js.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
      have hj := job_cost j
      omega
  have he := route_cost S T s P Z 0 (js.flatMap Job.commands)
  simp only [build, pathRows, List.length_append, List.length_cons]
  omega

#print axioms Study003.Graph.lower_degree
#print axioms Study003.Graph.exact_height
#print axioms Study003.Graph.build_connected
#print axioms Study003.Graph.build_covered
#print axioms Study003.Graph.size_bound

end
end Study003.Graph
