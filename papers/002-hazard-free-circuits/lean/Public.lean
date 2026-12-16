import Menu
import Bank

/-!
Executable public action for a pair of recoloring announcements.
Evaluate the interpolant at the required parameter instead of constructing
the symbolic polynomial in the circuit generator. The formal polynomial
is only used in the proof. Neither separating witnesses nor the speakers'
private lists are inputs of the generator.
-/
namespace Hazard.Build.Public
open Fast Recolor Finset Polynomial
variable {K I J D : Type} {b : ℕ} [Field K]

abbrev Points (D K : Type) (b : ℕ) := Fin b → D → K
abbrev Choice (D K J : Type) := (D → K) × J

def points (z : D → K) (x y : Points D K b) : Slot b → D → K
  | none => z
  | some (s,r) => (if s then x else y) r

def curveValue (nodes : Slot b → K) (pts : Slot b → D → K) (t : K) (d : D) : K :=
  ∑ r : Slot b, pts r d * ∏ i ∈ univ.erase r,
    ((nodes r - nodes i)⁻¹ * (t - nodes i))

noncomputable def poly (nodes : Slot b → K) (pts : Slot b → D → K) (d : D) :=
  Lagrange.interpolate univ nodes (fun s => pts s d)

theorem at_poly (nodes : Slot b → K) (pts : Slot b → D → K) (t : K) :
    curveValue nodes pts t = point (poly nodes pts) t := by
  funext d
  simp only [curveValue,point,poly,Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C,
    Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_sub,eval_X]

theorem hit (nodes : Slot b ↪ K) (pts : Slot b → D → K) (s : Slot b) :
    point (poly nodes pts) (nodes s) = pts s := by
  funext d
  exact Lagrange.eval_interpolate_at_node (fun j => pts j d)
    nodes.injective.injOn (mem_univ s)

theorem low (nodes : Slot b ↪ K) (pts : Slot b → D → K) (d : D) :
    (poly nodes pts d).natDegree ≤ 2*(b+1) := by
  apply (natDegree_le_of_degree_le
    (Lagrange.degree_interpolate_le (s := univ) (fun j => pts j d) nodes.injective.injOn)).trans
  rw [card_univ]
  exact (Nat.sub_le _ _).trans (slot_count b)

variable [DecidableEq K]

def choose (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (marker : K → K) (msg : Bool → Fast.Report K b)
    (order : List (K × J)) : (Bool ⊕ Option (K × J)) × ℕ :=
  let check := fun v => Menu.every (msg v) (fun r c =>
    decide (Menu.value c (nodes (some (v,r))) ≠ marker (nodes (some (v,r)))))
  let fits := fun u : K × J =>
    let test := fun (_r : Fin b) (c : Coeffs K b) =>
      decide (maps u.2 (Menu.value c u.1) = maps old (Menu.value c (nodes none)))
    decide (maps u.2 (marker u.1) = owner) &&
      Menu.every (msg true) test && Menu.every (msg false) test
  if check true then
    if check false then
      let out := Menu.scan fits order
      (.inr out.1,out.2)
    else (.inl true,0)
  else (.inl false,0)

theorem choose_eq (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (marker : K → K) (msg : Bool → Fast.Report K b)
    (order : List (K × J)) (pm : Coeffs K b) (h : marker = Menu.value pm) :
    choose maps old owner nodes marker msg order =
      Menu.select maps old owner nodes pm msg order := by
  subst marker
  rfl

def resolve (name : I → Name D) (maps : J → K → Color)
    (nodes : Slot b → K) (order : List (K × J)) (old : Choice D K J)
    (i : I) (owner : Color) (x y : Points D K b) (a d : Fast.Report K b) :
    Bool ⊕ Choice D K J :=
  let pts := points old.1 x y
  let marker := fun t => atPoint (name i) (curveValue nodes pts t)
  let msg := fun v : Bool => if v then a else d
  match (choose maps old.2 owner nodes marker msg order).1 with
  | .inl v => .inl v
  | .inr none => .inl false
  | .inr (some (t,j)) => .inr (curveValue nodes pts t,j)

def plan (name : I → Name D) (maps : J → K → Color)
    (nodes : Slot b → K) (order : List (K × J)) (start : J)
    (first : List (Points D K b)) (second : List (Fast.Report K b)) :
    Plan I (Choice D K J) (Points D K b) (Fast.Report K b) where
  color p i := maps p.2 (atPoint (name i) p.1)
  start := (fun _ => 0,start)
  first := first
  second := second
  resolve := resolve name maps nodes order

variable [Fintype K] [Fintype J]

theorem plan_sound [DecidableEq I] (large : 16*(b+1)^5 < Fintype.card K)
    (name : I → Name D) (length : ∀ i, ∀ r ∈ name i, r.length ≤ (b+1)^2)
    (diff : ∀ i j, i ≠ j → ∃ z : D → K, atPoint (name i) z ≠ atPoint (name j) z)
    (maps : J → K → Color) (cov : Covers (b+1) maps)
    (nodes : Slot b ↪ K) (order : List (K × J)) (allOrders : ∀ u, u ∈ order)
    (start : J) (blank : ∀ z, maps start z = .U)
    (first : List (Points D K b)) (second : List (Fast.Report K b))
    (all1 : ∀ x, x ∈ first) (all2 : ∀ x, x ∈ second) :
    (plan name maps nodes order start first second).Sound b := by
  refine ⟨fun _ => blank _,all1,all2,?_⟩
  rintro ⟨z₀,old⟩ i owner S
  obtain ⟨pos,listing⟩ := list_slots S i b
  have witness (j : I) : ∃ z : D → K, j ≠ i → atPoint (name j) z ≠ atPoint (name i) z := by
    by_cases h : j = i
    · exact ⟨z₀,fun he => (he h).elim⟩
    obtain ⟨z,hz⟩ := diff j i h
    exact ⟨z,fun _ => hz⟩
  choose z sep using witness
  let send (w : Word I) (r : Fin b) := z (pos w r)
  refine ⟨send,?_⟩
  intro x y
  let pts := points z₀ x y
  let curve := poly nodes pts
  let line (j) := along (name j) curve
  have deg (j) : (line j).natDegree ≤ 2*(b+1)^3 :=
    along_degree _ _ (length j) (low nodes pts)
  let pm := pack b (line i)
  have he : unpack pm = line i := unpack_pack (deg i)
  have statement : (fun t => atPoint (name i) (curveValue nodes pts t)) = Menu.value pm := by
    funext t
    rw [Menu.value_ok,he,at_poly]
    exact (along_eval _ _ _).symm
  let reply (w : Word I) : Fast.Report K b := fun r =>
    if pos w r = i then none else some (pack b (line (pos w r)))
  refine ⟨reply,?_⟩
  intro a d v w size missing firstEq secondEq
  let msg (s : Bool) := if s then a else d
  have valid : Valid nodes (unpack pm) v (msg v) := by
    rw [he]
    intro r c hc
    have eq : reply w = msg v := secondEq
    rw [← eq] at hc
    unfold reply at hc
    split at hc
    next => contradiction
    next different =>
      obtain rfl := Option.some.inj hc
      rw [unpack_pack (deg (pos w r))]
      have hh : point curve (nodes (some (v,r))) = z (pos w r) :=
        (hit nodes pts (some (v,r))).trans (congrFun firstEq.symm r)
      unfold line
      rw [along_eval,along_eval,hh]
      exact sep (pos w r) different
  have ans := Menu.select_ok large maps cov old owner nodes pm msg order allOrders
  have link := choose_eq maps old owner nodes _ msg order pm statement
  simp only [plan,resolve]
  unfold pts msg at link
  rw [link]
  rcases ans with ⟨side,eq,invalid⟩ | ⟨⟨t,j⟩,eq,ok⟩
  · rw [eq]
    exact (bool_opp (show v ≠ side from fun e => invalid (e ▸ valid))).symm
  · rw [eq]
    refine ⟨?_,?_⟩
    · have h : maps j ((unpack pm).eval t) = owner := ok.1
      rw [he] at h
      rw [at_poly]
      exact (congrArg (maps j) (along_eval (name i) curve t).symm).trans h
    · intro l hl
      obtain ⟨r,hr⟩ := listing w size l hl
      have ne : l ≠ i := fun e => missing (e ▸ hl)
      have got : msg v r = some (pack b (line l)) := by
        have eq' : reply w = msg v := secondEq
        rw [← eq']
        unfold reply
        rw [hr,if_neg ne]
      have same := ok.2 v r _ got
      rw [unpack_pack (deg l)] at same
      unfold line curve at same
      rw [along_eval,along_eval,hit] at same
      rw [at_poly]
      exact same

#print axioms plan_sound

end Hazard.Build.Public
