import ResolverSum

/-! Lagrange evaluation on the public slots and evaluation of the
marked input's name, including repeated coordinates in a monomial. -/
namespace Hazard.Build.Resolver
open Fast Public Recolor Finset

namespace Expr
variable {K D : Type} [Field K] {b : ℕ}

def pool (b : ℕ) : List (Slot b) :=
  (none :: ((List.finRange b).map (fun i => some (true,i)) ++
    (List.finRange b).map (fun i => some (false,i)))).dedup

theorem pool_set (b : ℕ) : (pool b).toFinset = univ := by
  ext i
  rcases i with (_ | ⟨(_|_),i⟩) <;> simp [pool]

theorem pool_nd (b : ℕ) : (pool b).Nodup := List.nodup_dedup _

theorem pool_len (b : ℕ) : (pool b).length ≤ 2*(b+1) := by
  rw [← List.toFinset_card_of_nodup (pool_nd b),pool_set,card_univ]
  exact slot_count b

def except (i : Slot b) := (pool b).filter (· != i)

theorem except_set (i : Slot b) : (except i).toFinset = univ.erase i := by
  ext j
  simp [except,List.toFinset_filter,pool_set]

def factor (nodes : Slot b → K) (t : K) (i j : Slot b) : Expr K :=
  .mul (.inv (.sub (.val (nodes i)) (.val (nodes j)))) (.sub (.val t) (.val (nodes j)))

def curve (nodes : Slot b → K) (pts : Slot b → D → K) (t : K) (d : D) : Expr K :=
  total (fun i => .mul (.val (pts i d)) (product (factor nodes t i) (except i))) (pool b)

theorem curve_eq (nodes : Slot b → K) (pts : Slot b → D → K) (t : K) (d : D) :
    (curve nodes pts t d).eval = curveValue nodes pts t d := by
  unfold curve curveValue
  rw [total_eq,← List.sum_toFinset _ (pool_nd b),pool_set]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (except i).Nodup := (pool_nd b).filter _
  simp only [Function.comp_apply,eval,product_eq,← List.prod_toFinset _ h,except_set]
  exact congrArg (pts i d * ·) (Finset.prod_congr rfl fun _ _ => rfl)

def curveTime (b : ℕ) := loop (2*(b+1)) (1+loop (2*(b+1)) 8+1)

theorem loop_mono {l r c v : ℕ} (a : l ≤ r) (d : c ≤ v) : loop l c ≤ loop r v := by
  unfold loop
  gcongr

theorem curve_le (nodes : Slot b → K) (pts : Slot b → D → K) (t : K) (d : D) :
    (curve nodes pts t d).size ≤ curveTime b := by
  unfold curve curveTime
  refine (lengths _ _ _ ?_).1.trans (loop_mono (pool_len b) le_rfl)
  intro i _
  simp only [size]
  have h : (except i).length ≤ 2*(b+1) := (List.length_filter_le _ _).trans (pool_len b)
  have := (lengths (factor nodes t i) (except i) 8 (fun _ _ => le_rfl)).2.trans
    (loop_mono h le_rfl)
  omega

def name (xs : List (List D)) (z : D → Expr K) := total (product z) xs

theorem name_eq [DecidableEq D] (xs : List (List D)) (nd : xs.Nodup) (z : D → Expr K) :
    (name xs z).eval = atPoint xs.toFinset (eval ∘ z) := by
  unfold name atPoint
  rw [total_eq,List.sum_toFinset _ nd]
  exact congrArg List.sum (List.map_congr_left fun _ _ => product_eq _ _)

theorem name_le (xs : List (List D)) (z : D → Expr K) (u l c : ℕ)
    (hu : xs.length ≤ u) (hl : ∀ x ∈ xs, x.length ≤ l) (hc : ∀ i, (z i).size ≤ c) :
    (name xs z).size ≤ loop u (loop l c) := by
  refine (lengths _ _ _ ?_).1.trans (loop_mono hu le_rfl)
  intro x hx
  exact (lengths z _ _ (fun i _ => hc i)).2.trans (loop_mono (hl x hx) le_rfl)

#print axioms curve_eq
end Expr

end Hazard.Build.Resolver
