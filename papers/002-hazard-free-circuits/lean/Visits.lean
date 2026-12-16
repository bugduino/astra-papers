import Generated

/-!
Count calls to the recoloring resolver over the actual nested loops.
A call can test at most one full public parameter/map list and search
at most one previous state table. Counts concern trials and key
comparisons, not the bit complexity of one trial or key comparison.
-/
namespace Hazard.Build
open Fast Public Emit Recolor
variable {I C U V T A : Type} {k n b : ℕ}

def countList (xs : List T) (f : T → ℕ) := (xs.map f).sum
def countPairs (xs : List T) (f : T → T → ℕ) :=
  countList xs fun x => countList xs (f x)

theorem count_le (xs : List T) {g f : T → ℕ} (h : ∀ t, f t ≤ g t) :
    countList xs f ≤ countList xs g := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih => exact Nat.add_le_add (h t) ih

theorem count_const (xs : List T) (m : ℕ) : countList xs (fun _ => m) = xs.length*m := by
  induction xs with
  | nil => simp [countList]
  | cons t xs ih =>
    change m+countList xs (fun _ => m) = _
    rw [ih,List.length_cons,Nat.succ_mul,add_comm]

theorem count_pairs (xs : List T) (m : ℕ) :
    countPairs xs (fun _ _ => m) = xs.length*(xs.length*m) := by
  simp only [countPairs,count_const]

theorem count_join (xs : List T) (s : Bool) {f : T → Wire I} {g : T → ℕ}
    (h : ∀ t, g t ≤ (f t).cost) :
    countList xs g ≤ (join s f xs).cost := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons t xs ih => exact Nat.le_succ_of_le (Nat.add_le_add (h t) ih)

theorem count_duel (xs : List T) {f : T → T → Wire I} {g : T → T → ℕ}
    (h : ∀ x y, g x y ≤ (f x y).cost) :
    countPairs xs g ≤ (duel xs f).cost :=
  count_join _ true fun x => count_join _ false (h x)

def resolverCalls (p : Plan I C U V) :=
  p.first.length*(p.first.length*(p.second.length*(p.second.length*1)))

theorem count_reroute (p : Plan I C U V) (old i owner cont) :
    resolverCalls p ≤ (reroute p old i owner cont).cost := by
  unfold resolverCalls
  rw [← count_pairs,← count_pairs]
  apply count_duel
  intro x y
  apply count_duel
  intro a d
  cases p.resolve old i owner x y a d <;> exact le_rfl

def litCalls (p : Plan I C U V) (block : I → A) (z : Key A C k) (i : I) (a : Bool) :=
  if combine block p.color z.1 i = .U then
    if 0 < remaining z.2 (!a) then resolverCalls p else 0
  else 0

def sourceCalls (p : Plan I C U V) (src : List (Op I)) (block : I → A) (z : Key A C k) :=
  countList src fun op => match op with
    | .inp i => litCalls p block z i false + litCalls p block z i true
    | _ => 0

def countFixed (p : Plan I C U V) (src : List (Op I)) (block : I → A)
    (keys : List (Key A C k)) (msgs : List (Report k)) :=
  (2*k+1)*countList keys (fun z => msgs.length*(msgs.length*sourceCalls p src block z))

def calls (s : Schedule n k b) (p : Plan (Fin n) C U V) (cs : List C) (src : List (Op (Fin n))) :=
  let keys := states cs p.start (Packing.blockLimit k b) k
  countPairs s.hashes fun f _ => countList (s.parts f) fun block =>
    countFixed p src block keys (reports k)

section
variable [DecidableEq I] [DecidableEq A]

theorem count_lit (p : Plan I C U V) (all : List I) (hash : Bool → I → Fin k)
    (block : I → A) (z : Key A C k) (prev : Key A C k → Wire I)
    (r : Pair k) (i : I) (a : Bool) :
    litCalls p block z i a ≤ (literal p all hash block z prev r i a).cost := by
  unfold litCalls literal
  dsimp only
  split
  · split
    · exact Nat.le_succ_of_le (Nat.le_succ_of_le (count_reroute _ _ _ _ _))
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem count_copy (p : Plan I C U V) (src : List (Op I)) (all : List I)
    (hash : Bool → I → Fin k) (block : I → A) (z : Key A C k)
    (prev : Key A C k → Wire I) (r : Pair k) :
    sourceCalls p src block z ≤ (copy src (literal p all hash block z prev r)).cost := by
  let f := literal p all hash block z prev r
  suffices sourceCalls p src block z ≤ (load f src).2 from Nat.le_succ_of_le this
  induction src with
  | nil => exact le_rfl
  | cons op t ih =>
    rw [load]
    cases op with
    | inp i =>
      change litCalls p block z i false + litCalls p block z i true + sourceCalls p t block z ≤
        (load f t).2 + (f i false).cost + (f i true).cost
      rw [add_comm _ (sourceCalls _ _ _ _),← add_assoc]
      exact Nat.add_le_add (Nat.add_le_add ih (count_lit _ _ _ _ _ _ _ _ _))
        (count_lit _ _ _ _ _ _ _ _ _)
    | con | neg | gate =>
      simp only [sourceCalls,countList,List.map_cons,List.sum_cons,zero_add] at ih ⊢
      exact ih.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem count_visit (p : Plan I C U V) (src : List (Op I)) (all : List I)
    (msgs : List (Report k)) (hash : Bool → I → Fin k) (block : I → A) (z : Key A C k)
    (prev : Key A C k → Wire I) :
    msgs.length*(msgs.length*sourceCalls p src block z) ≤
      (visit p src all msgs hash block z prev).cost := by
  rw [← count_pairs]
  exact count_duel _ (fun _ _ => count_copy _ _ _ _ _ _ _ _)
end

theorem count_levels [DecidableEq T] (keys : List T) (step : Step T I) (g : T → ℕ)
    (h : ∀ t prev, g t ≤ (step t prev).cost) (r : ℕ) :
    r*countList keys g ≤ (levels keys step r).2 := by
  induction r with
  | zero => rw [zero_mul]; exact Nat.zero_le _
  | succ r ih =>
    rw [Nat.succ_mul,levels]
    simp only [List.map_map,Function.comp_def]
    exact Nat.add_le_add ih (count_le keys fun t => h t _)

theorem calls_le [DecidableEq C] (s : Schedule n k b)
    (p : Plan (Fin n) C U V) (cs : List C) (src : List (Op (Fin n))) :
    calls s p cs src ≤ (synth s p cs src).cost := by
  apply count_duel
  intro f g
  apply count_join
  intro part
  exact count_levels _ (visit p src (List.finRange n) (reports k)
    (fun v => if v then f else g) part) _ (fun _ _ => count_visit _ _ _ _ _ _ _ _) _

def comparisons [DecidableEq T] (t : T) : Board T I → ℕ
  | [] => 0
  | (key,_) :: l => if t = key then 1 else comparisons t l + 1

theorem comparisons_le [DecidableEq T] (t : T) (l : Board T I) :
    comparisons t l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨key,_⟩ := x
    rw [comparisons,List.length_cons]
    split <;> omega

theorem previous_bound [DecidableEq T] (keys : List T) (step : Step T I) (r : ℕ) (t : T) :
    comparisons t (levels keys step r).1 ≤ keys.length := by
  apply (comparisons_le _ _).trans
  cases r
  · exact Nat.zero_le _
  · simp [levels]

theorem candidate_bound {K J : Type} [Field K] [DecidableEq K]
    (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (marker : K → K) (msg : Bool → Fast.Report K b)
    (order : List (K × J)) :
    (Public.choose maps old owner nodes marker msg order).2 ≤ order.length := by
  unfold Public.choose
  dsimp only
  split
  · split
    · exact Menu.scan_bound _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

def overhead (n k : ℕ) :=
  let b := Packing.width n
  (2^(37*(b+1)))^(Packing.blockLimit k b) * (k+1)^2 + msgSlots b ^ 2 + 1

open Packing in
theorem overhead_bound :
    ∃ c : ℕ, ∀ n k : ℕ, 1 ≤ k → k ≤ n → overhead n k ≤ 2^(c*k)*(n+1)^c := by
  have hp := ((state_size.times ((smallK.add (number 1)).power 2)).add
    (message_size.power 2)).add (number 1)
  obtain ⟨c,h⟩ := hp
  refine ⟨c,fun n k hk hn => ?_⟩
  have ht := h ⟨n,k,0,hk,hn⟩
  dsimp only [Input.base] at ht
  rw [mul_one,mul_pow,← pow_mul (2:ℕ) k c,mul_comm k c] at ht
  exact ht

/-- Charge every resolver call the whole candidate list and the whole
state table even when its actual two searches return immediately. -/
def allowance (s : Schedule n k b) (kit : Kit n b) (src : List (Op (Fin n))) : ℕ :=
  letI := kit.field
  letI := kit.eqD
  letI := kit.eqK
  let keys := states (indices kit.data) (menu kit.data).start (Packing.blockLimit k b) k
  let order := kit.data.fieldList ×ˢ kit.data.mapList
  calls s (menu kit.data) (indices kit.data) src * (keys.length+order.length+1)

theorem allowance_le (s : Schedule n k (Packing.width n))
    (kit : Kit n (Packing.width n)) (src : List (Op (Fin n))) :
    allowance s kit src ≤ (produce s kit src).cost * overhead n k := by
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  have count := states_size (menu kit.data).start (Packing.blockLimit k (Packing.width n)) k
    (index_bound kit.good)
  rw [Fintype.card_fin] at count
  have pairs := Menu.index_space (kit.good.nf.length_le_card.trans kit.good.small)
    (kit.good.nm.length_le_card.trans kit.good.mapsBound)
  rw [← List.length_product] at pairs
  exact Nat.mul_le_mul (calls_le _ _ _ _)
    (Nat.add_le_add_right (Nat.add_le_add count pairs) _)

/-- Uniform size, allocation, and transition-search probe bounds for
a single verified public package that serves all source programs. -/
theorem transition_bound :
    ∃ d : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n),
      let s := (Tables.scheduleFor n k hk hn).val
      let kit := concreteKit (Packing.enough n)
      ∀ src : List (Op (Fin n)),
        let out := produce s kit src
        let budget := 2^(d*k)*(n+1)^d*(src.length+1)
        Safe k (source src).eval out.net ∧ out.cost ≤ budget ∧
          out.net.size ≤ budget ∧ allowance s kit src ≤ budget := by
  obtain ⟨a,alloc⟩ := generated_bound
  obtain ⟨c,probe⟩ := overhead_bound
  refine ⟨a+c,fun n k hk hn => ?_⟩
  let s := (Tables.scheduleFor n k hk hn).val
  let kit := concreteKit (Packing.enough n)
  have h := alloc n k hk hn
  refine fun src => ?_
  obtain ⟨sem,fee,nodes⟩ := h src
  have eq : 2^((a+c)*k)*(n+1)^(a+c)*(src.length+1) =
      2^(a*k)*(n+1)^a*(src.length+1)*(2^(c*k)*(n+1)^c) := by
    rw [add_mul,pow_add,pow_add]
    ring
  have up : 2^(a*k)*(n+1)^a*(src.length+1) ≤ 2^((a+c)*k)*(n+1)^(a+c)*(src.length+1) := by
    rw [eq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨sem,fee.trans up,nodes.trans up,(allowance_le s kit src).trans
    ((Nat.mul_le_mul fee (probe n k hk hn)).trans eq.ge)⟩

#print axioms calls_le
#print axioms candidate_bound
#print axioms previous_bound
#print axioms transition_bound

end Hazard.Build
