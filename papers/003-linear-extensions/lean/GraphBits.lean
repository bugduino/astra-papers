import Graph

/-! Sums over the orientations of actual upper vertices along a route. -/
namespace Study003.Graph
noncomputable section
open Classical
open Study003.Orders
open Study003.Link

variable {U : Type}

abbrev Bits (n : ℕ) := Fin n → Bool

def pushBit {n : ℕ} (b : Bool) (x : Bits n) : Bits (n+1) :=
  Fin.cons (α := fun _ => Bool) b x

def headBit {n : ℕ} (x : Bits (n+1)) : Bool := x 0

def remaining {n : ℕ} (x : Bits (n+1)) : Bits n := Fin.tail (α := fun _ => Bool) x

theorem bit_sum {n : ℕ} (f : Bits (n+1) → ℝ) :
    (∑ x, f x) = (∑ xs : Bits n, f (pushBit false xs)) +
                    ∑ xs : Bits n, f (pushBit true xs) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

def tailAt (test : Test) : Pair → (ss : List Step) → Bool → Bits ss.length → ℝ
  | S, [], i, _ => terminal test (readPair S i)
  | S, s :: rest, i, bs =>
      edge S s i (headBit bs) * tailAt test s.dest rest (headBit bs) (remaining bs)

def pathAt (test : Test) (S : Pair) (ss : List Step) (bs : Bits (ss.length+1)) : ℝ :=
  (readPair S (headBit bs)).y * tailAt test S ss (headBit bs) (remaining bs)

theorem tail_sum (test : Test) (S : Pair) (ss : List Step) (i : Bool) :
    (∑ bs, tailAt test S ss i bs) = tailSum test S ss i := by
  induction ss generalizing S i with
  | nil =>
    change (∑ bs : Bits 0, tailAt test S [] i bs) = _
    rw [Fintype.sum_unique]
    rfl
  | cons s rest ih =>
    change (∑ bs : Bits (rest.length+1), tailAt test S (s :: rest) i bs) = _
    rw [bit_sum, tailSum, ← ih s.dest false, ← ih s.dest true, Finset.mul_sum, Finset.mul_sum]
    simp only [tailAt, headBit, remaining, pushBit, Fin.cons_zero, Fin.tail_cons]

theorem path_sum (test : Test) (S : Pair) (ss : List Step) :
    (∑ bs, pathAt test S ss bs) = pathSum test S ss := by
  rw [bit_sum, pathSum, ← tail_sum test S ss false, ← tail_sum test S ss true,
    Finset.mul_sum, Finset.mul_sum]
  simp only [pathAt, headBit, remaining, pushBit, Fin.cons_zero, Fin.tail_cons]

/-- Simultaneous alignment of a graph's link addresses and sorted numerical
steps. A different destination bit is read at every step. -/
def Aligned (f : U → ℝ) : List (Arc U) → (ss : List Step) → Bits ss.length → Prop
  | [], [], _ => True
  | a :: ps, s :: ss, bs =>
      a.mode.kind f = s.kind ∧ pairAt f a.dest = readPair s.dest (headBit bs) ∧
      pairAt f a.third = readPair s.third s.bit ∧ Aligned f ps ss (remaining bs)
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False

theorem aligned_route (test : Test) (f : U → ℝ) {A : Ports U} {S : Pair} {i : Bool}
    {ps : List (Arc U)} {ss : List Step} {bs : Bits ss.length}
    (h : pairAt f A = readPair S i) (ha : Aligned f ps ss bs) :
    routeValue test f A ps = tailAt test S ss i bs := by
  induction ss generalizing A S i ps with
  | nil =>
    cases ps with
    | nil => rw [routeValue, tailAt, h]
    | cons => exact False.elim ha
  | cons s rest ih =>
    cases ps with
    | nil => exact False.elim ha
    | cons a ps =>
      obtain ⟨hk,hd,ht,hr⟩ := ha
      rw [routeValue, tailAt, edge, hk, h, hd, ht, ih hd hr]

theorem endpoint_at [Fintype U] {m : ℕ} (test : Test) (y : Label U m) (hm : 0 < m)
    {A : Ports U} {S : Pair} {ps : List (Arc U)} {ss : List Step}
    (bs : Bits (ss.length+1)) (extra : Rows U)
    (h : pairAt (coord y) A = readPair S (headBit bs))
    (ha : Aligned (coord y) ps ss (remaining bs)) :
    endpoint test (Rel (pathRows A ps ++ extra)) y (finish A ps false) (finish A ps true) =
      pathAt test S ss bs * eval (coord y) extra := by
  rw [graph_endpoint y hm, aligned_route test _ h ha, pathAt, ← h]
  rfl

/-- Summing the raw, actual graph endpoints over all path bits gives the
paper's path sum times any extra rows independent of the path bits. -/
theorem endpoint_path_sum [Fintype U] {m : ℕ} (test : Test) (hm : 0 < m)
    (A : Ports U) (ps : List (Arc U)) (extra : Rows U) (S : Pair) (ss : List Step)
    (labels : Bits (ss.length+1) → Label U m) (c : ℝ)
    (h : ∀ bs, pairAt (coord (labels bs)) A = readPair S (headBit bs))
    (ha : ∀ bs, Aligned (coord (labels bs)) ps ss (remaining bs))
    (he : ∀ bs, eval (coord (labels bs)) extra = c) :
    (∑ bs, endpoint test (Rel (pathRows A ps ++ extra)) (labels bs)
      (finish A ps false) (finish A ps true)) = pathSum test S ss * c := by
  rw [← path_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun bs _ => by
    rw [endpoint_at test _ hm bs extra (h bs) (ha bs), he]

#print axioms Study003.Graph.path_sum
#print axioms Study003.Graph.endpoint_path_sum

end
end Study003.Graph
