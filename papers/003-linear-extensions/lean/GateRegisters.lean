import GateLayer

/-! Prefix scans compute the offsets for an entire register layer.
A layer may contain projections and zero-width runs. -/
namespace Study003.Stacks.Layout.Gate
open Compiler Fast Tape
variable {A : Type} [Size A] [Wire A] {f : A → ℕ → Fragment} {m n : A → ℕ}

abbrev Registers (f : A → ℕ → Fragment) := FormFast (fun z : A × ℕ => f z.1 z.2)

theorem fast_cost (h : Registers f) : MapFast (fun x => cost (f x)) := by
  let ys := fun z : A × ℕ => (List.range z.2).map (fun i => List.replicate ((f z.1 i).width) ())
  have L : Fast (fun z => (ys z).length) := second.cast (fun _ => by simp [ys])
  have W : Fast (fun z : (A × ℕ) × ℕ => spanAt (ys z.1) z.2) := by
    have I : Fast (fun z : (A × ℕ) × ℕ => (z.1.1,z.2)) := (first.trans first).pair second
    apply ((second.lt (first.trans second)).cond (I.trans h.width) (const zero)).cast
    rintro ⟨⟨a,i⟩,j⟩
    by_cases H : j < i
    · simp [ys,spanAt,H,List.getElem?_eq_getElem]
    · simp [ys,spanAt,H,List.getElem?_eq_none
        (show (List.range i).length ≤ j by simpa using le_of_not_gt H)]
  apply (tokenCount (rs:=ys) L W).cast
  intro z
  simp [ys,List.length_flatten,Function.comp_def,cost]

theorem fast_above (h : Registers f) (hm : Fast m) :
    MapFast (fun x => above (f x) (m x)) := by
  have P := fast_cost h
  exact (first.trans ((same.pair hm).trans P)).minus ((same.par inc).trans P)

theorem fast_route (h : Registers f) (hm : Fast m) :
    MapFast (fun x => route (f x) (m x)) :=
  ((same.pair (fast_above h hm)).trans h.root).plus (fast_cost h)

theorem fast_bundle (h : Registers f) (hm : Fast m) :
    Codes (fun x => bundle (f x) (m x)) := by
  have K : Fast (fun z : A × ℕ => (z.1,m z.1-1-z.2)) :=
    first.pair (((first.trans hm).trans dec).minus second)
  have J := h.items.pull (K.pair (K.trans (fast_above h hm)))
  apply (Series.collect (f:=fun a i => (f a (m a-1-i)).items (above (f a) (m a) (m a-1-i)))
    hm initCode J).cast
  intro a
  rw [bundle,List.range_eq_range',List.reverse_range',List.flatMap_map]
  simp [Function.comp_def,← List.range_eq_range']

theorem cost_lt (f : ℕ → Fragment) (i j : ℕ) (h : i < j) (p : 0 < (f i).width) :
    cost f i < cost f j := by
  have H : Monotone (cost f) := monotone_nat_of_le_succ (fun k => by rw [cost_next];omega)
  exact lt_of_lt_of_le (by rw [cost_next];omega) (H (show i+1 ≤ j from h))

variable {I : A → Type} {s : ∀ a, Fin (m a) → Witness.Tree (I a)}
  {w : ∀ a, I a → Fin (n a)}

def layerPlan {i j : ℕ} (a : Layer i j) : Plan i j := ⟨a.width,a.p,a.read⟩

theorem ready (hm : Fast m) (h : Registers f)
    (e : ∀ a i, fragment (fun x => (w a x).val) (s a i) = f a i.val) :
    Ready (fun a => layerPlan (layer (m a) (s a) (w a))) := by
  have H (a : A) := layer_eq (s a) (w a) (f a) (e a)
  exact ⟨(fast_bundle h hm).cast (fun a => (H a).1.symm),
    _,fast_route h hm,fun a => (H a).2.2.2⟩

theorem local_read {m n : ℕ} {I : Type} (s : Fin m → Witness.Tree I) (w : I → Fin n)
    (h : ∀ i, 0 < (s i).size) (i : Fin m) :
    let a := layer m s w
    (a.read i).val < (ops a.p).length := by
  let f := fun j : ℕ => if e : j < m then fragment (fun x => (w x).val) (s ⟨j,e⟩)
    else Fragment.bit false
  have e (j : Fin m) : fragment (fun x => (w x).val) (s j) = f j.val := by simp [f,j.isLt]
  obtain ⟨_,l,_,u⟩ := layer_eq s w f e
  have z (d : ℕ) : (f i.val).root d = 0 := by
    rw [← e i]
    have H := h i
    cases he : s i <;> try rfl
    simp [he,Witness.Tree.size] at H
  dsimp only
  rw [l,u,route,z,Nat.zero_add]
  exact cost_lt _ _ _ i.isLt (by rw [← e,frag_width]; exact h i)

#print axioms ready

end Study003.Stacks.Layout.Gate
