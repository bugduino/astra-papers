import ResolverCost

/-! The metered action implements the same public decision on every
transcript, including the default branch when the search fails. -/
namespace Hazard.Build.Resolver
open Fast Recolor Public BinaryField.Scan
variable {K I J D : Type} {b : ℕ} [Field K] [DecidableEq K] [Evaluator K] [Fintype D]

def vector (nodes : Slot b → K) (pts : Slot b → D → K) (t : K) :=
  Evaluator.read ∘ Expr.curve nodes pts t

omit [DecidableEq K] [Fintype D] in
theorem vector_eq (nodes : Slot b → K) (pts : Slot b → D → K) (t : K) :
    vector nodes pts t = curveValue nodes pts t  := by
  funext i
  simp only [vector,Function.comp_apply,Evaluator.sound,Expr.curve_eq]

def action (xs : List (List D)) (maps : J → K → Color) (nodes : Slot b → K)
    (order : List (K × J)) (old : Choice D K J) (owner : Color)
    (x y : Points D K b) (a d : Fast.Report K b) : Job (Bool ⊕ Choice D K J) :=
  let pts := points old.1 x y
  let marker := fun t => Expr.name xs (Expr.curve nodes pts t)
  let r := search maps old.2 owner nodes marker (fun v => if v then a else d) order
  let out := match r.out with
    | .inl v => .inl v
    | .inr none => .inl false
    | .inr (some (t,j)) => .inr (vector nodes pts t,j)
  ⟨out,r.cost+Fintype.card D * Expr.curveTime b+1⟩

theorem action_eq [DecidableEq D] (name : I → Name D) (i : I)
    (xs : List (List D)) (nd : xs.Nodup) (he : xs.toFinset = name i)
    (maps : J → K → Color) (nodes : Slot b → K) (order : List (K × J))
    (old : Choice D K J) (owner : Color) (x y : Points D K b) (a d : Fast.Report K b) :
    (action xs maps nodes order old owner x y a d).out =
      Public.resolve name maps nodes order old i owner x y a d := by
  let pts := points old.1 x y
  have hv : Expr.eval ∘ (fun t => Expr.name xs (Expr.curve nodes pts t)) =
      fun t => atPoint (name i) (curveValue nodes pts t) := by
    funext t
    rw [Function.comp_apply,Expr.name_eq _ nd,he]
    apply congrArg (atPoint (name i))
    exact funext (Expr.curve_eq _ _ _)
  simp only [action,search_eq,Public.resolve]
  rw [hv]
  generalize (Public.choose maps old.2 owner nodes
    (fun t => atPoint (name i) (curveValue nodes pts t))
    (fun v => if v then a else d) order).1 = z
  rcases z with v | (_ | ⟨t,j⟩) <;> simp only [vector_eq]

def actionTime (b : ℕ) :=
  let c := Expr.loop (2^(b+1)) (Expr.loop ((b+1)^2) (Expr.curveTime b))
  searchTime b c (32*(b+1)^5 * 2^(17*(b+1))) + (b+1)*Expr.curveTime b+1

structure Spells [DecidableEq D] (b : ℕ) (s : Name D) (xs : List (List D)) : Prop where
  nodup : xs.Nodup
  same : xs.toFinset = s
  length : xs.length ≤ 2^(b+1)

theorem action_spec [DecidableEq D] [Fintype K] [Fintype J] (p : Data I K J D b)
    (ok : Adequate p) (i : I) (xs : List (List D)) (hx : Spells b (p.name i) xs)
    (old : Choice D K J) (owner : Color) (x y : Points D K b) (a d : Fast.Report K b) :
    let r := action xs p.maps p.nodes (p.fieldList ×ˢ p.mapList) old owner x y a d
    r.out = (menu p).resolve old i owner x y a d ∧ r.cost ≤ actionTime b := by
  refine ⟨action_eq p.name i xs hx.nodup hx.same _ _ _ _ _ _ _ _ _,?_⟩
  have hl : (p.fieldList ×ˢ p.mapList).length ≤ 32*(b+1)^5 * 2^(17*(b+1)) := by
    rw [List.length_product]
    exact Nat.mul_le_mul (ok.nf.length_le_card.trans ok.small)
      (ok.nm.length_le_card.trans ok.mapsBound)
  have short : ∀ s ∈ xs, s.length ≤ (b+1)^2 := by
    intro s hs
    apply ok.names i
    rw [← hx.same]
    exact List.mem_toFinset.mpr hs
  have hm := fun t => Expr.name_le xs (Expr.curve p.nodes (points old.1 x y) t) _ _ _
    hx.length short (Expr.curve_le _ _ _)
  exact Nat.add_le_add_right (Nat.add_le_add
    (search_le _ _ _ _ _ hm _ _ hl) (Nat.mul_le_mul_right _ ok.dimsBound)) _


end Hazard.Build.Resolver
