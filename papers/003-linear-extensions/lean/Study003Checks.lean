import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Local checks for Study 003, Comparing linear extension counts at height two

Companion to Sections 4–6 of the draft dated 15 December 2026.
Tested with Lean 4.19.0 and mathlib v4.19.0.
Run "lake env lean Study003Checks.lean" in a project with these dependencies.

These lemmas verify algebraic components over the reals. They do not prove
Theorem 1. In particular, they do not model posets, the order-polytope
integral, the compiler from counting problems, or complexity classes.
-/

namespace Study003
noncomputable section

/- A path of links, after the values of the third pairs have been fixed.
The two weights are for equal and different orientations of consecutive
path pairs, respectively. False denotes orientation zero. -/

def orient (third : Bool) (e u : ℝ) : ℝ × ℝ :=
  if third then (u, e) else (e, u)

theorem third_sign (third : Bool) (e u : ℝ) :
    (orient third e u).1 - (orient third e u).2 =
      (if third then -(1 : ℝ) else 1) * (e - u) := by
  cases third <;> simp [orient]

/-- Sum over all subsequent orientations. The endpoint magnitude is B. -/
def walks (B : ℝ) : List (ℝ × ℝ) → Bool → ℝ
  | [], b => if b then -B else B
  | (e, u) :: rest, b => e * walks B rest b + u * walks B rest (!b)

def differences (links : List (ℝ × ℝ)) : ℝ :=
  (links.map (fun p => p.1 - p.2)).prod

theorem walks_eval (B : ℝ) (links : List (ℝ × ℝ)) (b : Bool) :
    walks B links b = (if b then -B else B) * differences links := by
  induction links generalizing b with
  | nil => simp [walks, differences]
  | cons p rest ih =>
    obtain ⟨e,u⟩ := p
    cases b <;> simp [walks, ih, differences] <;> ring

/-- Equation (1) with third-pair signs absorbed into the link differences.
For the two terminal factors use B = d_m and B = 1, respectively. -/
theorem path_sum (low high B : ℝ) (links : List (ℝ × ℝ)) :
    high * walks B links false + low * walks B links true =
      (high - low) * B * differences links := by
  simp only [walks_eval, Bool.false_eq_true, if_false, if_true]
  ring

/-- Equation (2). The arguments are the named auxiliary entries A₀,A₁,
the literal's two entries τ and its partner, then the two cutoffs. -/
def six (a b x y r q : ℝ) : ℝ :=
  let l := min r q
  min b q * min b (min x l) * min a l *
    min a (min x q) * min a (min y l) * min b (min y l)

theorem reversed_cut (a b x y r q : ℝ) (h : q ≤ r) :
    six a b x y r q = six b a x y r q := by
  simp only [six, min_eq_right h]
  ring

/-- In sorted order, a is the smaller auxiliary entry and x,y are the
smaller and larger variable entries. No order between a and x is required. -/
def base (a x y r : ℝ) : ℝ :=
  a * (min a x * min r x) * (min a y * min r y)

theorem literal_table (a b x y r q : ℝ)
    (ha : a < r) (hx : x < r) (hr : r < q) (hb : q < b) (hy : q < y) :
    six a b x y r q = base a x y r * q ∧
    six b a x y r q = base a x y r * r ∧
    six a b y x r q = base a x y r * q ∧
    six b a y x r q = base a x y r * q := by
  have aq := ha.trans hr
  have xq := hx.trans hr
  have ry := hr.trans hy
  have rb := hr.trans hb
  have xb := xq.trans hb
  have ay := aq.trans hy
  simp only [six, base, min_eq_left hr.le, min_eq_left ha.le, min_eq_left hx.le,
    min_eq_right hx.le, min_eq_left aq.le, min_eq_left xq.le, min_eq_right hb.le,
    min_eq_right hy.le, min_eq_right ry.le, min_eq_left ry.le, min_eq_right rb.le,
    min_eq_right xb.le, min_eq_left ay.le]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem base_pos (a x y r : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hy : 0 < y) (hr : 0 < r) : 0 < base a x y r := by
  unfold base
  positivity

/- The following clause functions subtract the product in the second
column of the literal table from the product in the first. Each occurrence
may have its own completely different C, held fixed as the truth bits vary. -/

def right (r q c : ℝ) (x : Bool) : ℝ := c * (if x then r else q)

def clause1 (r q c : ℝ) (x : Bool) : ℝ :=
  c*q - right r q c x

def clause2 (r q c d : ℝ) (x y : Bool) : ℝ :=
  (c*q)*(d*q) - right r q c x * right r q d y

def clause3 (r q c d e : ℝ) (x y z : Bool) : ℝ :=
  (c*q)*(d*q)*(e*q) - right r q c x * right r q d y * right r q e z

theorem list_one (r q c : ℝ) (x : Bool) :
    clause1 r q c x = if x.toNat = 1 then c * (q-r) else 0 := by
  cases x <;> simp [clause1, right]
  ring

/-- A two-entry list gives the main clause and a binary exclusion. -/
theorem list_two (r q c d e f : ℝ) (x y : Bool) :
    clause2 r q c d x y * clause2 r q e f (!x) (!y) =
      if x.toNat + y.toNat = 1 then c*d*e*f * q^2 * (q-r)^2 else 0 := by
  cases x <;> cases y <;> simp [clause2, right] <;> ring

/-- A three-entry list gives a main clause and three binary exclusions.
The nine occurrence constants need not coincide. -/
def tripleWeight (r q c d e f g h i j k : ℝ) : ℝ :=
  c*d*e*f*g*h*i*j*k * q^4 * (q-r)^3 * (q^2-r^2)

theorem list_three (r q c d e f g h i j k : ℝ) (x y z : Bool) :
    clause3 r q c d e x y z * clause2 r q f g (!x) (!y) *
    clause2 r q h i (!x) (!z) * clause2 r q j k (!y) (!z) =
      if x.toNat + y.toNat + z.toNat = 1
      then tripleWeight r q c d e f g h i j k else 0 := by
  cases x <;> cases y <;> cases z <;>
    simp [clause2, clause3, right, tripleWeight] <;> ring

theorem singleWeight_pos (r q c : ℝ) (hrq : r < q) (hc : 0 < c) :
    0 < c * (q-r) :=
  mul_pos hc (sub_pos.mpr hrq)

theorem doubleWeight_pos (r q c d e f : ℝ) (hr : 0 < r) (hrq : r < q)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    0 < c*d*e*f * q^2 * (q-r)^2 := by
  have hq := hr.trans hrq
  have ht := sub_pos.mpr hrq
  positivity

theorem tripleWeight_pos (r q c d e f g h i j k : ℝ) (hr : 0 < r) (hrq : r < q)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hh : 0 < h) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    0 < tripleWeight r q c d e f g h i j k := by
  have hq := hr.trans hrq
  have ht := sub_pos.mpr hrq
  have hu : 0 < q^2 - r^2 := by
    rw [sq_sub_sq]
    positivity
  unfold tripleWeight
  exact mul_pos (by positivity) hu

#print axioms Study003.third_sign
#print axioms Study003.path_sum
#print axioms Study003.reversed_cut
#print axioms Study003.literal_table
#print axioms Study003.base_pos
#print axioms Study003.list_one
#print axioms Study003.list_two
#print axioms Study003.list_three
#print axioms Study003.singleWeight_pos
#print axioms Study003.doubleWeight_pos
#print axioms Study003.tripleWeight_pos

end
end Study003
