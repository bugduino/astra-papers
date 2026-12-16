import Endpoints
import LinkAssembly

/-!
Two-level graphs for Study 003. A lower vertex is a position in a list
of upper-neighbor lists. Equal lists at different positions represent
different vertices. The relation is the one used by the finite-grid counts.
-/

namespace Study003.Graph
noncomputable section
open Classical
open Study003.Orders
open Study003.Link

variable {U : Type}

abbrev Rows (U : Type) := List (List U)
abbrev Ports (U : Type) := Bool → U

def Rel (rs : Rows U) (a : Fin rs.length) (b : U) : Prop := b ∈ rs.get a

def minimum (f : U → ℝ) : List U → ℝ
  | [] => 1
  | x :: xs => min (f x) (minimum f xs)

def eval (f : U → ℝ) (rs : Rows U) : ℝ := (rs.map (minimum f)).prod

theorem eval_append (f : U → ℝ) (a b : Rows U) :
    eval f (a ++ b) = eval f a * eval f b := by
  rw [eval, eval, eval, List.map_append, List.prod_append]

private def imin {m : ℕ} (y : U → Fin m) : List U → ℕ
  | [] => m
  | x :: xs => min (y x).val (imin y xs)

private theorem imin_spec {m : ℕ} (y : U → Fin m) (xs : List U) (i : ℕ) :
    i < imin y xs ↔ i < m ∧ ∀ u ∈ xs, i < (y u).val := by
  induction xs with
  | nil => simp [imin]
  | cons u us ih => rw [imin, lt_min_iff, ih, List.forall_mem_cons, and_left_comm]

theorem cutoff_rows [Fintype U] {m : ℕ} (y : Label U m) (hm : 0 < m)
    (rs : Rows U) (a : Fin rs.length) :
    (cutoff (Rel rs) y.val a : ℝ) / m = minimum (coord y) (rs.get a) := by
  have he : cutoff (Rel rs) y.val a = imin y.val (rs.get a) :=
    eq_of_forall_lt_iff fun i => (below_cutoff _ _ _ i).trans (imin_spec _ _ _).symm
  rw [he]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  generalize rs.get a = xs
  induction xs with
  | nil => simp [imin, minimum, hm'.ne']
  | cons u us ih =>
    rw [imin, Nat.cast_min, ← min_div_div_right hm'.le, ih, minimum, coord]

/-- Every repeated row contributes its own factor to the product. -/
theorem scaled_rows [Fintype U] {m : ℕ} (y : Label U m) (hm : 0 < m) (rs : Rows U) :
    scaledProduct (Rel rs) y = eval (coord y) rs := by
  simp only [scaledProduct, cutoff_rows y hm]
  rw [← List.toFinset_finRange, List.prod_toFinset _ (List.nodup_finRange _)]
  have he : (List.finRange rs.length).map rs.get = rs := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  change ((List.finRange rs.length).map ((minimum (coord y)) ∘ rs.get)).prod = _
  rw [← List.map_map, he]
  rfl

def pairAt (f : U → ℝ) (A : Ports U) : Pair := ⟨f (A false),f (A true)⟩

/-- Only the three named upper vertices are used for an uncapped triple. -/
def tripleRow (A B C : Ports U) (d i j : Bool) (z : Option U) : List U :=
  A i :: B j :: C (i ^^ j ^^ d) :: z.toList

def triples (A B C : Ports U) (d : Bool) (z : Option U) : Rows U :=
  [tripleRow A B C d false false z, tripleRow A B C d false true z,
    tripleRow A B C d true false z, tripleRow A B C d true true z]

def cap (f : U → ℝ) : Option U → ℝ
  | none => 1
  | some z => f z

theorem triples_eval (f : U → ℝ) (hf : ∀ u, f u ≤ 1) (A B C : Ports U)
    (d : Bool) (z : Option U) :
    eval f (triples A B C d z) = H (pairAt f A) (pairAt f B) (pairAt f C) (cap f z) d := by
  have hc : minimum f z.toList = cap f z := by
    cases z with
    | none => rfl
    | some u => exact min_eq_left (hf u)
  cases d <;> simp [eval, triples, tripleRow, minimum, hc, H, pairAt, Link.m, mul_assoc]

inductive Mode (U : Type) where
  | L (r : U)
  | R (q : U)
  | D

def Mode.kind (f : U → ℝ) : Mode U → Kind
  | .L r => .L (f r)
  | .R q => .R (f q)
  | .D => .D

def links (A B C : Ports U) : Mode U → Rows U
  | .L r => triples A B C true (some r)
  | .R q => triples A B C true none ++ triples A B C false (some q)
  | .D => triples A B C true none

theorem links_eval (f : U → ℝ) (hf : ∀ u, f u ≤ 1) (A B C : Ports U) (t : Mode U) :
    eval f (links A B C t) = F (t.kind f) (pairAt f A) (pairAt f B) (pairAt f C) := by
  cases t <;> simp only [links, eval_append, triples_eval f hf, Mode.kind, F, cap]

/-- The order of neighbors agrees with literal() in reduction.py. -/
def sixRows (A T : Ports U) (positive : Bool) (r q : U) : Rows U :=
  [[A true,q], [A true,T positive,r,q], [A false,r,q], [A false,T positive,q],
    [A false,T (!positive),r,q], [A true,T (!positive),r,q]]

theorem six_eval (f : U → ℝ) (hf : ∀ u, f u ≤ 1) (A T : Ports U)
    (positive : Bool) (r q : U) :
    eval f (sixRows A T positive r q) =
      six (f (A false)) (f (A true)) (f (T positive)) (f (T (!positive))) (f r) (f q) := by
  simp only [sixRows, eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, minimum, min_eq_left (hf q), six, mul_assoc]

/-- The next path step must start at the present destination. -/
structure Arc (U : Type) where
  mode : Mode U
  dest : Ports U
  third : Ports U

def route : Ports U → List (Arc U) → Rows U
  | _, [] => []
  | A, p :: rest => links A p.dest p.third p.mode ++ route p.dest rest

def finish : Ports U → List (Arc U) → Ports U
  | A, [] => A
  | _, p :: rest => finish p.dest rest

def pathRows (A : Ports U) (ps : List (Arc U)) : Rows U :=
  [A true] :: route A ps

/-- The raw product for one choice of all orientations. -/
def routeValue (test : Test) (f : U → ℝ) : Ports U → List (Arc U) → ℝ
  | A, [] => terminal test (pairAt f A)
  | A, p :: rest =>
    F (p.mode.kind f) (pairAt f A) (pairAt f p.dest) (pairAt f p.third) *
      routeValue test f p.dest rest

theorem route_eval (test : Test) (f : U → ℝ) (hf : ∀ u, f u ≤ 1)
    (A : Ports U) (ps : List (Arc U)) :
    terminal test (pairAt f (finish A ps)) * eval f (route A ps) =
      routeValue test f A ps := by
  induction ps generalizing A with
  | nil => simp [route, finish, eval, routeValue]
  | cons p rest ih =>
    rw [route, finish, eval_append, links_eval f hf, routeValue, ← ih]
    ring

theorem path_eval (test : Test) (f : U → ℝ) (hf : ∀ u, f u ≤ 1)
    (A : Ports U) (ps : List (Arc U)) :
    terminal test (pairAt f (finish A ps)) * eval f (pathRows A ps) =
      f (A true) * routeValue test f A ps := by
  have he : eval f (pathRows A ps) = f (A true) * eval f (route A ps) := by
    simp only [pathRows, eval, List.map_cons, List.prod_cons, minimum, min_eq_left (hf _)]
  rw [he, ← route_eval test f hf]
  ring

/-- Compatibility with the exact finite-grid endpoint sums. -/
theorem graph_endpoint [Fintype U] {m : ℕ} (y : Label U m) (hm : 0 < m)
    (test : Test) (A : Ports U) (ps : List (Arc U)) (extra : Rows U) :
    endpoint test (Rel (pathRows A ps ++ extra)) y (finish A ps false) (finish A ps true) =
      coord y (A true) * routeValue test (coord y) A ps * eval (coord y) extra := by
  have hf (u : U) : coord y u ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mpr
      (Nat.cast_le.mpr (y.val u).isLt.le)
  rw [endpoint, scaled_rows y hm, eval_append, ← mul_assoc, ← path_eval test _ hf]
  rfl

#print axioms Study003.Graph.scaled_rows
#print axioms Study003.Graph.triples_eval
#print axioms Study003.Graph.six_eval
#print axioms Study003.Graph.graph_endpoint

end
end Study003.Graph
