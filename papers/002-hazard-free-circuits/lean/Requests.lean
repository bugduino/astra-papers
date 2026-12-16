import TableWork

/-! Generating the whole prescription table, including duplicate
color assignments off the requested set. No enumeration of subsets
of the circuit inputs or of functions on the circuit inputs is used. -/
namespace Hazard.Build.Costed
open BinaryField.Scan Recolor
variable {K : Type} [DecidableEq K] [Fintype K]

def masks (xs : List K) := xs.sublists.map List.toFinset

omit [Fintype K] in
theorem masks_full (xs : List K) (full : ∀ i, i ∈ xs) (s : Finset K) :
    s ∈ masks xs := by
  refine List.mem_map.mpr ⟨xs.filter (· ∈ s),
    List.mem_sublists.mpr (List.filter_sublist ..),?_⟩
  ext
  simp [full]

theorem length_eq (xs : List K) (nd : xs.Nodup) (full : ∀ i, i ∈ xs) :
    xs.length = Fintype.card K := by
  rw [← List.toFinset_card_of_nodup nd,
    show xs.toFinset = Finset.univ by ext; simp [full], Finset.card_univ]

omit [DecidableEq K] in
theorem single (xs : List K)
    (len : xs.length = Fintype.card K) (full : ∀ i, i ∈ xs) : xs.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ?_).1
  exact ⟨fun f => List.mem_iff_get.mp (full f),by rw [Fintype.card_fin,len]⟩

def raw (xs : List K) (fs : List (K → Color)) := masks xs ×ˢ fs

omit [Fintype K] in
theorem raw_full (xs : List K) (full : ∀ i, i ∈ xs) (r : Request K) :
    r ∈ raw xs (Greedy.colors xs) :=
  List.mem_product.mpr ⟨masks_full xs full r.1,functions_full Color.U
    (by decide : ∀ c : Color, c ∈ [Color.A,.B,.U]) full r.2⟩

omit [Fintype K] in
theorem raw_len (xs : List K) :
    (raw xs (Greedy.colors xs)).length = 2^xs.length * 3^xs.length := by
  rw [raw,List.length_product,masks,List.length_map,List.length_sublists,
    Greedy.colors,functions_length]
  rfl

theorem raw_unique (xs : List K) (nd : xs.Nodup) (full : ∀ i, i ∈ xs) :
    (raw xs (Greedy.colors xs)).Nodup := by
  apply single _ _ (raw_full xs full)
  rw [raw_len,length_eq xs nd full,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fun,color_card]

def init (xs : List K) (fs : List (K → Color)) (b : ℕ) :=
  let v := raw xs fs
  let k := select (fun r : Request K => ⟨decide (r.1.card ≤ 2*b),r.1.card+3⟩) v
  let n := xs.length
  Job.mk k.out (vecTime n 2 (2^n) + loop (2^n) (loop n (n+2)) +
    loop (2^n) (loop fs.length 3) + k.cost)

def startTime (n : ℕ) :=
  vecTime n 2 (2^n) + loop (2^n) (loop n (n+2)) +
    loop (2^n) (loop (3^n) 3) + loop (2^n*3^n) (n+3)

theorem init_spec (xs : List K) (nd : xs.Nodup) (full : ∀ i, i ∈ xs) (b : ℕ) :
    let a := init xs (Greedy.colors xs) b
    a.out.Nodup ∧ a.out.toFinset = Greedy.requests K b ∧ a.cost ≤ startTime xs.length := by
  simp only [init,select_eq]
  refine ⟨(raw_unique xs nd full).filter _,?_,?_⟩
  · ext r
    simp [Greedy.requests,raw_full xs full]
  · have eq : (Greedy.colors xs).length = 3^xs.length := by
      rw [Greedy.colors, functions_length]; rfl
    unfold startTime
    rw [eq]
    apply Nat.add_le_add_left
    rw [← raw_len]
    apply select_le
    exact fun r _ => Nat.add_le_add_right ((Finset.card_le_univ r.1).trans
      (length_eq xs nd full).symm.le) _

end Hazard.Build.Costed
