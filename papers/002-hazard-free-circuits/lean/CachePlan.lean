import Transcript

/-! The table plan uses two searches. Their list lengths are bounded
independently of the circuit that is about to be compiled. -/
namespace Hazard.Build.Costed
open BinaryField.Scan Recolor
variable {I C U V : Type} [DecidableEq I] [DecidableEq C] [DecidableEq U] [DecidableEq V]

local instance pairReports {A B : Type} [DecidableEq A] [DecidableEq B] :
    DecidableEq ((A × A) × B × B) := inferInstance

def cache (is : List I) (cs : List C) (us : List U) (vs : List V) (start : C)
    (paint : C × I → Job Color) (ask : Transcript I C U V → Job (Bool ⊕ C)) :=
  let a := fill (cs ×ˢ is) paint
  let d := fill (allQueries is cs us vs) ask
  let out : Plan I C U V :=
    ⟨fun c i => (look .U (c,i) a.out).out, start,us,vs,
      fun c i o x y r s => (look (Sum.inl false : Bool ⊕ C) (c,i,o,(x,y),r,s) d.out).out⟩
  Job.mk out (a.cost+d.cost)

theorem cache_eq (p : Plan I C U V) (is : List I) (cs : List C)
    (paint : C × I → Job Color) (ask : Transcript I C U V → Job (Bool ⊕ C))
    (hi : ∀ i, i ∈ is) (hc : ∀ c, c ∈ cs)
    (hu : ∀ u, u ∈ p.first) (hv : ∀ v, v ∈ p.second)
    (hp : ∀ z, (paint z).out = p.color z.1 z.2)
    (ha : ∀ t, (ask t).out = answer p t) :
    (cache is cs p.first p.second p.start paint ask).out = p := by
  have P (c : C) (i : I) := (fill_eq (cs ×ˢ is) paint .U (c,i)
    (List.mem_product.mpr ⟨hc c,hi i⟩)).trans (hp _)
  have A (t) := (fill_eq _ ask (Sum.inl false : Bool ⊕ C) t
    (queries_full _ _ _ _ hi hc hu hv t)).trans (ha _)
  simp only [cache,P,A,answer]

def cacheTime (n c u v f g : ℕ) :=
  loop (c*n) (f+1) + loop (queryNumber n c u v) (g+1)

theorem cache_le (is : List I) (cs : List C) (us : List U) (vs : List V) (start : C)
    (paint : C × I → Job Color) (ask : Transcript I C U V → Job (Bool ⊕ C))
    (n c u v f g : ℕ) (hi : is.length ≤ n) (hc : cs.length ≤ c)
    (hu : us.length ≤ u) (hv : vs.length ≤ v)
    (hp : ∀ z, (paint z).cost ≤ f) (ha : ∀ t, (ask t).cost ≤ g) :
    (cache is cs us vs start paint ask).cost ≤ cacheTime n c u v f g := by
  refine Nat.add_le_add ((fill_spec _ paint _ hp).2.trans (loop_le ?_ le_rfl))
    ((fill_spec _ ask _ ha).2.trans (loop_le ?_ le_rfl))
  · rw [List.length_product]
    exact Nat.mul_le_mul hc hi
  · rw [query_len]
    unfold queryNumber
    gcongr

open Fast Public Resolver Direct.Flat
variable {n b : ℕ} {K D J : Type} [Field K] [DecidableEq K] [Evaluator K]
  [DecidableEq D] [Fintype D] [DecidableEq J]

def makeCache (p : Data (Fin n) K J D b) (xs : Fin n → List (List D)) :=
  cache (List.finRange n) (indices p) (sends p) (replies p) (fun _ => 0,p.start)
    (paintCell p xs) (reply p xs)

def allowance (n b : ℕ) :=
  cacheTime n (palette b) (msgSlots b) (msgSlots b) (paintTime b) (replyTime b)

theorem make_spec [Fintype K] [Fintype J] (p : Data (Fin n) K J D b) (ok : Adequate p)
    (xs : Fin n → List (List D)) (hx : ∀ i, Spells b (p.name i) (xs i)) :
    (makeCache p xs).out = menu p ∧ (makeCache p xs).cost ≤ allowance n b := by
  obtain ⟨_,u,v,_⟩ := menu_sound ok
  have sm := menu_small ok
  have all := indices_all ok
  exact ⟨cache_eq (menu p) _ _ _ _ List.mem_finRange all u v
    (fun z => (paint_spec p ok xs hx z).1) (fun t => (reply_spec p ok xs hx t).1),
    cache_le _ _ _ _ _ _ _ _ _ _ _ _ _ List.length_finRange.le (index_bound ok) sm.1 sm.2
      (fun z => (paint_spec p ok xs hx z).2) (fun t => (reply_spec p ok xs hx t).2)⟩

open Packing
theorem expr_small {a c : Input → ℕ} (h : Small a) (g : Small c) :
    Small (fun x => Expr.loop (a x) (c x)) :=
  (h.times (g.add (number 1))).add (number 1)

theorem width_exp (a : ℕ) :
    Small (fun x => 2^(a*(Packing.width x.n + 1))) := by
  simpa only [pow_one] using (exp_width a 1)

theorem action_small : Small (fun x => actionTime (Packing.width x.n)) :=
  dominated (width_exp 56) (fun _ => action_bound _)

theorem allowance_small : Small (fun x => allowance x.n (Packing.width x.n)) := by
  have two : Small (fun x => 2^(Packing.width x.n+1)) := by
    simpa only [one_mul] using width_exp 1
  have paint := (expr_small two (expr_small (width_small.power 2) (number 1))).add (number 1)
  have pay := action_small.add ((loop_small width_small (number 2)).add (number 1))
  have pal := width_exp 37
  have m := message_size.times message_size
  have rows := pal.times (smallN.times ((number 3).times (m.times m)))
  exact (loop_small (pal.times smallN) (paint.add (number 1))).add
    (loop_small rows (pay.add (number 1)))

end Hazard.Build.Costed
