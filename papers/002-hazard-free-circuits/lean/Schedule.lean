import Tables

/-!
Bob's schedule. Enumerate weak compositions with the remaining budget
as a parameter, so a prefix over budget has no descendants. For each
profile sort the dependent product of its local families by their
tables of values. Number the used block labels consecutively.
-/
namespace Hazard.Build.Tables
open Packing Finset
variable {n k b a m : ℕ}

def rows (k : ℕ) : (m a : ℕ) → List (Fin m → Fin (k+1))
  | 0, _ => [fun _ => 0]
  | m+1, a =>
    ((List.finRange (k+1)).filter (fun i => i.val ≤ a)).flatMap fun i =>
      (rows k m (a-i.val)).map fun f => Fin.cons i f

theorem rows_mem (v : Fin m → Fin (k+1)) (h : ∑ i, (v i).val ≤ a) : v ∈ rows k m a := by
  induction m generalizing a with
  | zero =>
    rw [rows,List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ m ih =>
    rw [Fin.sum_univ_succ] at h
    rw [rows]
    refine List.mem_flatMap.mpr ⟨v 0,List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true (by omega)⟩,
      List.mem_map.mpr ⟨fun i => v i.succ,ih _ (by omega),?_⟩⟩
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp

def profileList (k b : ℕ) : List (Profile k b) :=
  ((rows k (k/b+1) k).filterMap fun v =>
    if h : ∑ i, (v i).val ≤ k then some (⟨v,h⟩ : Profile k b) else none).dedup

theorem prof_mem (v : Profile k b) : v ∈ profileList k b := by
  rw [profileList,List.mem_dedup]
  refine List.mem_filterMap.mpr ⟨v.val,rows_mem _ v.property,?_⟩
  rw [dif_pos v.property]

theorem prof_size (k b : ℕ) : (profileList k b).length ≤ 2^(k+(k/b+1)) :=
  (List.nodup_dedup _).length_le_card.trans (profiles k b)

def orderedList {T U : Type} [Fintype T] [LinearOrder U] (key : T → U) (inj : Function.Injective key) :
    {l : List T // (∀ t, t ∈ l) ∧ l.length = Fintype.card T} := by
  letI := LinearOrder.lift' key inj
  exact ⟨(univ : Finset T).sort (· ≤ ·),fun t => (mem_sort _).mpr (mem_univ t),
    (length_sort _).trans card_univ⟩

def partLabels (v : Profile k b) (hb : 0 < b) : Parts v ↪ Fin (blockLimit k b) := by
  let key (p : Parts v) := [p.fst.val,p.snd.val]
  have inj : Function.Injective key := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    simp only [key,List.cons.injEq] at he
    have := Fin.ext he.1
    subst j
    rw [Fin.ext he.2.1]
  let L := orderedList key inj
  exact labels L.val L.property.1 (L.property.2.le.trans (parts_count v hb))

def choiceKey (H : Maps n) (v : Profile k b) (c : Choices H v) :=
  (List.finRange (k/b+1)).map fun i => (List.finRange n).map fun x => ((c i).val x).val

theorem key_inj (H : Maps n) (v : Profile k b) : Function.Injective (choiceKey H v) := by
  intro c d h
  funext i
  apply Subtype.ext
  funext x
  exact Fin.ext (List.map_inj_left.mp (List.map_inj_left.mp h i (List.mem_finRange _))
    x (List.mem_finRange _))

def listChoices (H : Maps n) (v : Profile k b) :
    {l : List (Choices H v) // (∀ t, t ∈ l) ∧ l.length = Fintype.card (Choices H v)} :=
  orderedList (choiceKey H v) (key_inj H v)

def automatic (n k b : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (hb : 1 ≤ b) (sz : n ≤ 2^(2^b)) :
    {s : Schedule n k b // s.Valid ∧ s.Small} := by
  let F := hashes n k hk hn
  let H : Maps n := fun i => (smallHashes n b hb sz i).val
  have hH (i) : Local n b i (H i) := (smallHashes n b hb sz i).property
  let blocks (f : Hashes n k) (v : Profile k b) (c : Choices H v) : Blocks n k b :=
    fun x => partLabels v hb (divide (coarse b f) c x)
  let pick (f : Hashes n k) (v : Profile k b) :=
    (listChoices H v).val.map (blocks f v)
  let ps (f) := (profileList k b).flatMap (pick f)
  refine ⟨⟨F.val,ps⟩,⟨F.property.2,?_,?_⟩,F.property.1,?_⟩
  · intro f S hs
    let a := coarse b f
    let v := profileOf a S hs
    obtain ⟨c,hc⟩ := bob a S H hH v (fun _ => rfl)
    exact ⟨blocks f v c,List.mem_flatMap.mpr ⟨v,prof_mem v,
      List.mem_map.mpr ⟨c,(listChoices H v).property.1 c,rfl⟩⟩,
      relabel_load (partLabels v hb) _ _ hc⟩
  · intro f p hp S inj
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
    exact relabel_load (partLabels v hb) _ _ (alice f S inj hb c)
  · intro f
    change (ps f).length ≤ _
    unfold ps
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ (2^(48*k)) ?_).trans ?_
    · intro t h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      unfold pick
      rw [List.length_map,(listChoices H v).property.2]
      exact choices_count H hH v
    · rw [List.length_map,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (prof_size k b)

def scheduleFor (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :=
  automatic n k (Packing.width n) hk hn (by exact Nat.succ_pos _) (enough n)

#guard (profileList 2 1).length == 10
#guard (scheduleFor 1 1 (by decide) (by decide)).val.hashes.length == 4
#guard ((scheduleFor 1 1 (by decide) (by decide)).val.parts (fun _ => 0)).length == 2

#print axioms automatic
#print axioms scheduleFor

end Hazard.Build.Tables
