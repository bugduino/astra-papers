import LookupTable

/-! Store all public queries. A transcript includes the previous
coloring, the marked position, owner, and both pairs of reports. -/
namespace Hazard.Build.Costed
open Fast Recolor Public BinaryField.Scan Resolver
variable {I C U V K D J : Type} {b : ℕ}

abbrev Transcript (I C U V : Type) := C × I × Color × (U × U) × V × V

def allQueries (is : List I) (cs : List C) (us : List U) (vs : List V) :
    List (Transcript I C U V) :=
  cs ×ˢ is ×ˢ [Color.A,.B,.U] ×ˢ (us ×ˢ us) ×ˢ (vs ×ˢ vs)

theorem queries_full (is : List I) (cs : List C) (us : List U) (vs : List V)
    (hi : ∀ i, i ∈ is) (hc : ∀ c, c ∈ cs) (hu : ∀ u, u ∈ us) (hv : ∀ v, v ∈ vs)
    (t : Transcript I C U V) : t ∈ allQueries is cs us vs := by
  rcases t with ⟨c,i,o,⟨x,y⟩,a,d⟩
  cases o <;> simp [allQueries,List.mem_product,hi,hc,hu,hv]

def queryNumber (n c u v : ℕ) := c*(n*(3*(u*u*(v*v))))

theorem query_len (is : List I) (cs : List C) (us : List U) (vs : List V) :
    (allQueries is cs us vs).length = queryNumber is.length cs.length us.length vs.length := by
  simp only [allQueries,List.length_product,queryNumber]
  rfl

variable [Field K] [DecidableEq K] [Evaluator K] [DecidableEq D] [Fintype D]
abbrev Ask (I D K J : Type) (b : ℕ) :=
  Transcript I (Choice D K J) (Points D K b) (Fast.Report K b)

def save (dims : List D) : (Bool ⊕ Choice D K J) → Job (Bool ⊕ Choice D K J)
  | .inl v => ⟨.inl v,1⟩
  | .inr (z,j) => one (fun x => .inr (x,j)) (freeze dims 0 z)

omit [Evaluator K] [DecidableEq K] [Fintype D] in
theorem save_spec (dims : List D) (full : ∀ i, i ∈ dims) (z : Bool ⊕ Choice D K J) :
    (save dims z).out = z ∧ (save dims z).cost ≤ loop dims.length 2 + 1 := by
  rcases z with v|⟨x,j⟩
  · exact ⟨rfl,Nat.succ_pos _⟩
  · simp only [save,one,freeze_eq dims full]
    exact ⟨trivial,Nat.add_le_add_right (freeze_le _ _ _) _⟩

def paintCell (p : Data I K J D b) (xs : I → List (List D)) (z : Choice D K J × I) :=
  let e := Expr.name (xs z.2) (fun d => Expr.val (z.1.1 d))
  Job.mk (p.maps z.1.2 (Evaluator.read e)) (e.size+1)

def reply (p : Data I K J D b) (xs : I → List (List D)) (t : Ask I D K J b) :=
  let ⟨c,i,o,⟨x,y⟩,a,d⟩ := t
  let r := action (xs i) p.maps p.nodes (p.fieldList ×ˢ p.mapList) c o x y a d
  let s := save p.dims r.out
  Job.mk s.out (r.cost+s.cost)

variable [Fintype K] [Fintype J]

def paintTime (b : ℕ) := Expr.loop (2^(b+1)) (Expr.loop ((b+1)^2) 1) + 1
def replyTime (b : ℕ) := actionTime b + (loop (b+1) 2+1)

theorem paint_spec (p : Data I K J D b) (ok : Adequate p)
    (xs : I → List (List D)) (hx : ∀ i, Spells b (p.name i) (xs i))
    (z : Choice D K J × I) :
    (paintCell p xs z).out = (menu p).color z.1 z.2 ∧
      (paintCell p xs z).cost ≤ paintTime b := by
  have h := hx z.2
  constructor
  · simp only [paintCell,Evaluator.sound,Expr.name_eq _ h.nodup,h.same]
    rfl
  · apply Nat.add_le_add_right
    refine Expr.name_le _ (fun d => Expr.val (z.1.1 d)) _ ((b+1)^2) 1 h.length ?_ (fun _ => le_rfl)
    intro s hs
    apply ok.names z.2
    rw [← h.same]
    exact List.mem_toFinset.mpr hs

def answer (p : Plan I C U V) (t : Transcript I C U V) :=
  let ⟨c,i,o,⟨x,y⟩,a,d⟩ := t
  p.resolve c i o x y a d

theorem reply_spec (p : Data I K J D b) (ok : Adequate p)
    (xs : I → List (List D)) (hx : ∀ i, Spells b (p.name i) (xs i))
    (t : Ask I D K J b) :
    (reply p xs t).out = answer (menu p) t ∧ (reply p xs t).cost ≤ replyTime b := by
  rcases t with ⟨c,i,o,⟨x,y⟩,a,d⟩
  let r := action (xs i) p.maps p.nodes (p.fieldList ×ˢ p.mapList) c o x y a d
  obtain ⟨he,hc⟩ := action_spec p ok i _ (hx i) c o x y a d
  have sz := ok.nd.length_le_card.trans ok.dimsBound
  obtain ⟨ha,hb⟩ := save_spec p.dims ok.allDims r.out
  exact ⟨ha.trans he,Nat.add_le_add hc (hb.trans (Nat.add_le_add_right
    (loop_le sz le_rfl) _))⟩

end Hazard.Build.Costed
