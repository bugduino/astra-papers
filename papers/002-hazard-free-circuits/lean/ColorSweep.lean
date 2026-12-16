import Requests

/-! The search order is fixed. Each round computes its winning map
once, and uses that same map to filter the remaining rows. -/
namespace Hazard.Build.Costed
open BinaryField.Scan Recolor
variable {K : Type} [DecidableEq K] [Fintype K]

def fits (xs : List K) (f : K → Color) (r : Request K) : Job Bool :=
  every (fun i => ⟨decide (i ∉ r.1 ∨ f i = r.2 i),r.1.card+2*xs.length+6⟩) xs

theorem fits_eq (xs : List K) (full : ∀ i, i ∈ xs) (f : K → Color) (r : Request K) :
    (fits xs f r).out = Greedy.ok f r := by
  apply Bool.eq_iff_iff.mpr
  rw [fits,every_eq,List.all_eq_true,Greedy.ok,decide_eq_true_iff]
  constructor
  · intro h i hi
    exact (of_decide_eq_true (h i (full i))).resolve_left (not_not.mpr hi)
  · intro h i _
    exact decide_eq_true (or_iff_not_imp_left.mpr fun hi => h i (not_not.mp hi))

def keep (xs : List K) (f : K → Color) (v : Bool) (S : List (Request K)) :=
  select (fun r => one (· == v) (fits xs f r)) S

theorem keep_eq (xs : List K) (full : ∀ i, i ∈ xs) (f : K → Color)
    (v : Bool) (S : List (Request K)) :
    (keep xs f v S).out = S.filter (fun r => Greedy.ok f r == v) := by
  simp only [keep,select_eq,one,fits_eq xs full]

theorem keep_set (xs : List K) (full : ∀ i, i ∈ xs) (f : K → Color)
    (v : Bool) (S : List (Request K)) :
    (keep xs f v S).out.toFinset = S.toFinset.filter (fun r => Greedy.ok f r = v) := by
  ext
  simp [keep_eq xs full]

def vote (xs : List K) (b : ℕ) (S : List (Request K)) (f : K → Color) :=
  let a := keep xs f true S
  Job.mk (decide (S.length ≤ 3^(2*b) * a.out.length))
    (a.cost+S.length+a.out.length+2*b+4)

theorem vote_eq (xs : List K) (full : ∀ i, i ∈ xs) (b : ℕ)
    (S : List (Request K)) (nd : S.Nodup) (f : K → Color) :
    (vote xs b S f).out = Greedy.enough b S.toFinset f := by
  have v : (keep xs f true S).out.Nodup := by rw [keep_eq xs full]; exact nd.filter _
  simp only [vote,Greedy.enough,← keep_set xs full f true S,
    List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup v]

def pick (xs : List K) (fs : List (K → Color)) (b : ℕ) (S : List (Request K)) :=
  one (fun o => o.getD (fun _ => Color.U)) (takeFirst (vote xs b S) fs)

theorem pick_eq (xs : List K) (full : ∀ i, i ∈ xs) (b : ℕ) (S : List (Request K))
    (nd : S.Nodup) :
    (pick xs (Greedy.colors xs) b S).out = Greedy.choose b xs S.toFinset := by
  simp only [pick,one,first_eq,vote_eq xs full b S nd,Greedy.choose]

def sweep (xs : List K) (fs : List (K → Color)) (b : ℕ) :
    ℕ → List (Request K) → Job (List (K → Color))
  | 0,_ => ⟨[],1⟩
  | t+1,S =>
    let f := pick xs fs b S
    let s := keep xs f.out false S
    let a := sweep xs fs b t s.out
    ⟨f.out :: a.out, f.cost+s.cost+a.cost+3⟩

theorem sweep_eq (xs : List K) (full : ∀ i, i ∈ xs) (b t : ℕ)
    (S : List (Request K)) (nd : S.Nodup) :
    (sweep xs (Greedy.colors xs) b t S).out = (Greedy.sweep b xs t S.toFinset).1 := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    let f := Greedy.choose b xs S.toFinset
    have ns : (keep xs f false S).out.Nodup := by rw [keep_eq xs full]; exact nd.filter _
    have rest : (keep xs f false S).out.toFinset = Greedy.rest b xs S.toFinset := by
      rw [keep_set xs full]
      ext
      simp [Greedy.rest,f]
    simp only [sweep,pick_eq xs full b S nd,Greedy.sweep]
    rw [ih _ ns,rest]

def rounds (b n : ℕ) := (3*n+1)*3^(2*b)

def buildMaps (xs : List K) (b : ℕ) :=
  let fs := vectors [Color.A,.B,.U] Color.U xs
  let s := init xs fs.out b
  let t := sweep xs fs.out b (rounds b xs.length) s.out
  Job.mk ((fun _ : K => Color.U) :: t.out) (fs.cost+s.cost+t.cost+xs.length+2*b+6)

theorem maps_eq (xs : List K) (nd : xs.Nodup) (full : ∀ i, i ∈ xs) (b : ℕ) :
    (buildMaps xs b).out = Greedy.maps b xs := by
  obtain ⟨hn,hs,_⟩ := init_spec xs nd full b
  have he : (vectors [Color.A,.B,.U] Color.U xs).out = Greedy.colors xs := vectors_eq _ _ _
  simp only [buildMaps,he,sweep_eq xs full b _ _ hn,hs,rounds,length_eq xs nd full,Greedy.maps]

end Hazard.Build.Costed
