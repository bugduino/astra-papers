import Extension

/-!
Deterministic greedy covering. In each pass visit the maps in the
enumerated order and pick the first one that covers at least the
guaranteed fraction of remaining requests. The same choice works
for all input circuits.
-/
namespace Hazard.Build.Greedy
open Recolor Finset
variable {K : Type} [Fintype K] [DecidableEq K] (b : ℕ) (xs : List K)

def colors := functions [Color.A,.B,.U] .U xs

def ok (f : K → Color) (r : Request K) : Bool :=
  decide (∀ x ∈ r.1, f x = r.2 x)

theorem ok_iff (f : K → Color) (r : Request K) :
    ok f r = true ↔ matchesOn r f := decide_eq_true_iff

def enough (S : Finset (Request K)) (f : K → Color) :=
  decide (S.card ≤ 3^(2*b) * (S.filter fun r => ok f r = true).card)

def choose (S : Finset (Request K)) : K → Color :=
  ((colors xs).find? (enough b S)).getD (fun _ => .U)

def rest (S : Finset (Request K)) :=
  S.filter (fun r => ¬ ok (choose b xs S) r = true)

def legal (S : Finset (Request K)) := ∀ r ∈ S, r.1.card ≤ 2*b

variable (full : ∀ i, i ∈ xs)

include full in
theorem choice (S : Finset (Request K)) (h : legal b S) :
    S.card + 3^(2*b) * (rest b xs S).card ≤ 3^(2*b) * S.card := by
  obtain ⟨f,hf⟩ := Recolor.pick (b:=b) S h
  have hm : f ∈ colors xs :=
    functions_full Color.U (by decide : ∀ c : Color, c ∈ [Color.A,.B,.U]) full f
  have he : enough b S f = true := by
    rw [enough,decide_eq_true_iff]
    convert hf using 3
    ext r
    simp [ok_iff]
  have good : enough b S (choose b xs S) = true := by
    unfold choose
    cases e : (colors xs).find? (enough b S) with
    | none => exact False.elim (List.find?_eq_none.mp e f hm he)
    | some a => exact List.find?_some e
  rw [enough,decide_eq_true_iff] at good
  let c := choose b xs S
  have part : (S.filter (fun r => ok c r = true)).card + (rest b xs S).card = S.card :=
    filter_card_add_filter_neg_card_eq_card _
  have aux := congrArg (fun z => 3^(2*b)*z) part
  dsimp only [c] at aux
  rw [mul_add] at aux
  omega

def sweep : ℕ → Finset (Request K) → List (K → Color) × Finset (Request K)
  | 0,S => ([],S)
  | t+1,S =>
    let z := sweep t (rest b xs S)
    (choose b xs S :: z.1,z.2)

theorem sweep_basic (n : ℕ) (S : Finset (Request K)) :
    let z := sweep b xs n S
    z.1.length = n ∧ z.2 ⊆ S ∧
      ∀ r ∈ S, r ∉ z.2 → ∃ f ∈ z.1, matchesOn r f := by
  induction n generalizing S with
  | zero => simp [sweep]
  | succ n ih =>
    obtain ⟨hl,hs,hh⟩ := ih (rest b xs S)
    rw [sweep]
    refine ⟨by simpa only [List.length_cons] using congrArg Nat.succ hl,
      Subset.trans hs (filter_subset _ _),?_⟩
    intro r hr hm
    by_cases h : ok (choose b xs S) r = true
    · exact ⟨_,List.mem_cons_self,(ok_iff ..).mp h⟩
    · obtain ⟨f,hf,he⟩ := hh r (mem_filter.mpr ⟨hr,h⟩) hm
      exact ⟨f,List.mem_cons_of_mem _ hf,he⟩

include full in
theorem sweep_bound (n : ℕ) (S : Finset (Request K)) (h : legal b S) :
    (3^(2*b)+n) * (sweep b xs n S).2.card ≤ 3^(2*b) * S.card := by
  induction n generalizing S with
  | zero => simp [sweep]
  | succ n ih =>
    let T := rest b xs S
    have step := choice b xs full S h
    have hu := ih T (fun r hr => h r (mem_filter.mp hr).1)
    have small := card_le_card (Subset.trans (sweep_basic b xs n T).2.1
      (show T ⊆ S from filter_subset _ _))
    rw [sweep]
    change (3^(2*b)+(n+1)) * (sweep b xs n T).2.card ≤ _
    rw [← add_assoc,add_mul _ 1,one_mul]
    dsimp only [T] at *
    omega

theorem sweep_add (i j : ℕ) (S : Finset (Request K)) :
    (sweep b xs (i+j) S).2 = (sweep b xs j (sweep b xs i S).2).2 := by
  induction i generalizing S with
  | zero => simp [sweep]
  | succ i ih =>
    rw [Nat.succ_add,sweep,sweep]
    exact ih _

include full in
theorem steps (i : ℕ) (S : Finset (Request K)) (h : legal b S) :
    2^i * (sweep b xs (i*3^(2*b)) S).2.card ≤ S.card := by
  induction i generalizing S with
  | zero => simp [sweep]
  | succ i ih =>
    let r := 3^(2*b)
    let T := (sweep b xs r S).2
    have half : 2*T.card ≤ S.card := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (3:ℕ)) (2*b))
      rw [← mul_assoc,mul_two]
      exact sweep_bound b xs full r S h
    have sub : T ⊆ S := (sweep_basic b xs r S).2.1
    rw [Nat.succ_mul,Nat.add_comm (i * _),sweep_add,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih T (fun x hx => h _ (sub hx)))).trans half

def requests (K : Type) [Fintype K] [DecidableEq K] (b : ℕ) :=
  (univ : Finset (Request K)).filter fun r => r.1.card ≤ 2*b

def maps := (fun _ : K => Color.U) ::
  (sweep b xs ((3*Fintype.card K+1)*3^(2*b)) (requests K b)).1

theorem maps_len : (maps b xs).length = (3*Fintype.card K+1)*3^(2*b)+1 := by
  rw [maps,List.length_cons,(sweep_basic b xs _ _).1]

include full in
theorem covers : Covers b (fun j : Fin (maps b xs).length => (maps b xs).get j) := by
  let S := requests K b
  let n := 3 * Fintype.card K + 1
  let z := sweep b xs (n*3^(2*b)) S
  have bound : S.card ≤ 2^(3 * Fintype.card K) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      color_card,← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have small : 2^n * z.2.card ≤ S.card :=
    steps b xs full n S (fun r hr => (mem_filter.mp hr).2)
  have he : z.2 = ∅ := by
    by_contra h
    have hu := (Nat.le_mul_of_pos_right _ (card_pos.mpr (nonempty_iff_ne_empty.mpr h))).trans small
    exact not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.lt_succ_self (3*Fintype.card K))) (hu.trans bound)
  intro s hs p
  have mem : (s,p) ∈ S := mem_filter.mpr ⟨mem_univ _,hs⟩
  have none : (s,p) ∉ z.2 := by rw [he]; simp
  obtain ⟨f,hf,ok⟩ := (sweep_basic b xs (n*3^(2*b)) S).2.2 _ mem none
  have h : f ∈ maps b xs := List.mem_cons_of_mem _ hf
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨j,ok⟩

theorem order_length (nd : xs.Nodup) (fill : ∀ i, i ∈ xs) :
    (colors xs).length = Fintype.card (K → Color) := by
  have he : xs.toFinset = univ := by ext; simp [fill]
  have hu := List.toFinset_card_of_nodup nd
  rw [he,card_univ] at hu
  rw [colors,functions_length,Fintype.card_fun,color_card,hu]
  rfl

#print axioms maps
#print axioms covers

#guard (maps 1 (List.finRange 2)).length == 64

end Hazard.Build.Greedy
