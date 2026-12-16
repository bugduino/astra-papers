import TableWork

/-! All raw prefixes of the profile generator, before deduplication.
A nonnegative remaining budget always permits the all-zero suffix. -/
namespace Hazard.Build.Costed
open Tables Packing
variable {k m a : ℕ}

theorem rows_correct (m : ℕ) (r : Fin m → Fin (k+1)) (h : r ∈ rows k m a) :
    ∑ i, (r i).val ≤ a := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [rows] at h
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    have le := of_decide_eq_true (List.mem_filter.mp hi).2
    have sum := ih f hf
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    omega

theorem rows_present (k m a : ℕ) : 0 < (rows k m a).length := by
  have h : (fun _ : Fin m => (0 : Fin (k+1))) ∈ rows k m a := rows_mem _ (by simp)
  exact List.length_pos_of_mem h

theorem rows_unique (k m a : ℕ) : (rows k m a).Nodup := by
  induction m generalizing a with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows,List.nodup_flatMap]
    constructor
    · intro i _
      refine (ih _).map ?_
      intro f g h
      funext j
      simpa using congrFun h j.succ
    · apply List.Pairwise.imp _ ((List.nodup_finRange (k+1)).filter _)
      intro i j h
      apply List.disjoint_left.mpr
      intro u hu hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,he⟩ := List.mem_map.mp hv
      exact h (by simpa using (congrFun he 0).symm)

theorem raw_profiles (k b : ℕ) : (rows k (k/b+1) k).length ≤ 2^(k+(k/b+1)) := by
  let l := rows k (k/b+1) k
  let enc : Fin l.length → Profile k b := fun i =>
    ⟨l.get i,rows_correct _ _ (List.get_mem l i)⟩
  have inj : Function.Injective enc := by
    intro i j h
    exact (List.nodup_iff_injective_get.mp (rows_unique _ _ _)) (congrArg Subtype.val h)
  simpa only [Fintype.card_fin] using
    (Fintype.card_le_of_injective enc inj).trans (profiles k b)

open BinaryField.Scan
variable {A B : Type}

def gather (f : A → Job (List B)) : List A → Job (List B)
  | [] => ⟨[],1⟩
  | i :: xs =>
    let z := f i
    let r := gather f xs
    ⟨z.out ++ r.out,z.cost+z.out.length+r.cost+3⟩

theorem gather_eq (f : A → Job (List B)) (xs : List A) :
    (gather f xs).out = xs.flatMap (fun i => (f i).out) := by
  induction xs <;> simp only [gather,List.flatMap_nil,List.flatMap_cons, *]

theorem gather_le (f : A → Job (List B)) (xs : List A) (c : ℕ)
    (h : ∀ i, (f i).cost ≤ (f i).out.length*c) (p : ∀ i, 0 < (f i).out.length) :
    (gather f xs).cost ≤ (gather f xs).out.length*(c+4)+1 := by
  induction xs with
  | nil => simp [gather]
  | cons i xs ih =>
    have := h i
    have := p i
    simp only [gather,List.length_append,add_mul,mul_add] at *
    omega

def rawRows (k : ℕ) : (m a : ℕ) → Job (List (Fin m → Fin (k+1)))
  | 0,_ => ⟨[fun _ => 0],2⟩
  | m+1,a =>
    let ls := select (fun i : Fin (k+1) => ⟨decide (i.val ≤ a),1⟩) (List.finRange (k+1))
    let g := gather (fun i =>
      let r := rawRows k m (a-i.val)
      let t := collect (fun f => ⟨(Fin.cons i f : Fin (m+1) → Fin (k+1)),1⟩) r.out
      ⟨t.out,r.cost+t.cost+1⟩) ls.out
    ⟨g.out,g.cost+ls.cost+k+3⟩

theorem rawRows_eq (k m a : ℕ) : (rawRows k m a).out = rows k m a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [rawRows,gather_eq,select_eq,collect_eq,ih,rows]

def perLevel (k : ℕ) := loop (k+1) 1+k+14

theorem rawRows_cost (k m a : ℕ) :
    (rawRows k m a).cost ≤ (rawRows k m a).out.length*(m*perLevel k+2) := by
  induction m generalizing a with
  | zero => simp [rawRows]
  | succ m ih =>
    let ls := select (fun i : Fin (k+1) => ⟨decide (i.val ≤ a),1⟩) (List.finRange (k+1))
    let g := fun i : Fin (k+1) =>
      let r := rawRows k m (a-i.val)
      let t := collect (fun f => ⟨(Fin.cons i f : Fin (m+1) → Fin (k+1)),1⟩) r.out
      Job.mk t.out (r.cost+t.cost+1)
    have len (i) : (g i).out.length = (rawRows k m (a-i.val)).out.length := by
      simp only [g,collect_eq,List.length_map]
    have pos (i) : 0 < (g i).out.length := by rw [len,rawRows_eq]; exact rows_present ..
    have work (i) : (g i).cost ≤ (g i).out.length*(m*perLevel k+2+6) := by
      have pay := collect_le (fun f : Fin m → Fin (k+1) => ⟨(Fin.cons i f : Fin (m+1) → Fin (k+1)),1⟩)
        (rawRows k m (a-i.val)).out 1 (by intros;exact le_rfl)
      have := ih (a-i.val)
      have h := pos i
      rw [len] at h ⊢
      rw [mul_add _ _ 6]
      simp only [g,loop] at pay ⊢
      omega
    have h := gather_le g ls.out _ work pos
    have l : ls.cost ≤ loop (k+1) 1 := by
      unfold ls
      refine (select_le _ _ 1 ?_).trans (loop_le List.length_finRange.le le_rfl)
      intros; exact le_rfl
    have r : 1 ≤ (gather g ls.out).out.length := by
      change 1 ≤ (rawRows k (m+1) a).out.length
      rw [rawRows_eq]
      exact rows_present ..
    have pay := Nat.le_mul_of_pos_left (loop (k+1) 1+k+4) r
    change (gather g ls.out).cost + ls.cost+k+3 ≤
      (gather g ls.out).out.length*((m+1)*perLevel k+2)
    rw [Nat.succ_mul,show m*perLevel k+perLevel k+2 =
      (m*perLevel k+2+6+4)+(loop (k+1) 1+k+4) by unfold perLevel; omega,mul_add]
    omega

end Hazard.Build.Costed
