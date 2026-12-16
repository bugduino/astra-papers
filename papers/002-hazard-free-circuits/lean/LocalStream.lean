import PartStream

/-! Supply each group from the actual local hash list, before set
conversion. A light group has just one choice. -/
namespace Hazard.Build.Costed.ScheduleRows
open Fast Public Packing Tables BinaryField.Scan
variable {n k b : ℕ}

def lists (sz : n ≤ 2^(2^b)) : Source n := fun v =>
  if light : v ≤ b then [fun _ => 0] else
    let F := family n v (2^b) (Nat.pow_pos (by decide)) (by omega) sz
    F.val.map fun f i => (f i).castSucc

theorem lists_eq (hb : 1 ≤ b) (sz : n ≤ 2^(2^b)) :
    support (lists sz) = fun v => (smallHashes n b hb sz v).val := by
  funext v
  by_cases light : v ≤ b
  · simp [support,lists,smallHashes,light]
  · simp only [support,lists,smallHashes,dif_neg light]

theorem lists_bound (sz : n ≤ 2^(2^b)) (v : ℕ) :
    0 < (lists sz v).length ∧ (lists sz v).length ≤ 2^(48*v) := by
  by_cases light : v ≤ b
  · simp [lists,light,Nat.one_le_pow]
  have pos : 0 < v := by omega
  let F := family n v (2^b) (Nat.pow_pos (by decide)) pos sz
  rw [lists,dif_neg light,List.length_map]
  change 0 < F.val.length ∧ F.val.length ≤ _
  constructor
  · obtain ⟨f,hf,_⟩ := F.property.2 ∅ (by simp)
    exact List.length_pos_of_mem hf
  · have val : v ≤ 2^v := Nat.lt_two_pow_self.le
    have vv : v^2 ≤ 2^(v+v) := by rw [sq,pow_add]; exact Nat.mul_le_mul val val
    have a1 : 2*(v^2*2^b) ≤ 2^(1+(v+v+b)) := by
      rw [pow_add,pow_one,pow_add _ (v+v)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ vv)
    have a2 : 4*v^2 ≤ 2^(2+(v+v)) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ vv
    refine F.property.1.trans ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left a1 _) a2)).trans ?_)
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def assign (f : Hashes n k) (v : Profile k b) (hb : 1 ≤ b) {H : Maps n}
    (c : Choices H v) : Blocks n k b :=
  fun x => partLabels v hb (divide (coarse b f) c x)

def blockRows (hb : 1 ≤ b) (f : Hashes n k) (v : Profile k b) (L : Source n) :=
  let v' := sortedChoices L v
  let ps := sortedParts v
  let a := collect (fun c => storeLabels hb f v ps.out rfl c) v'.out
  Job.mk a.out (a.cost+v'.cost+ps.cost)

def eachTime (n k b : ℕ) :=
  loop (2^(48*k)) (blockStoreTime n k b) + sortedTime n k b + sortTime k b

theorem block_ok (hb : 1 ≤ b) (f : Hashes n k) (v : Profile k b) (L : Source n)
    (bounds : ∀ j, 0 < (L j).length ∧ (L j).length ≤ 2^(48*j))
    (ok : ∀ j, Local n b j (support L j)) :
    (blockRows hb f v L).out =
      (listChoices (support L) v).val.map (fun c => assign f v hb c) ∧
    (blockRows hb f v L).out.length ≤ 2^(48*k) ∧
    (blockRows hb f v L).cost ≤ eachTime n k b := by
  obtain ⟨eq,h⟩ := sorted_choices L v bounds
  have H := (listChoices (support L) v).property.2.le.trans (choices_count _ ok v)
  have E (c : Choices (support L) v) :
      (storeLabels hb f v (sortedParts v).out rfl c).out = assign f v hb c :=
    (storeLabels_ok hb f v c).1
  simp only [blockRows,eq,collect_eq,E,List.length_map]
  exact ⟨trivial,H,Nat.add_le_add (Nat.add_le_add ((collect_le _ _ _ (fun c _ =>
      (storeLabels_ok hb f v c).2)).trans (loop_le H le_rfl)) h) (sorted_ok v hb).2⟩

theorem gather_cap {X Y : Type} (f : X → Job (List Y)) (xs : List X) (c : ℕ)
    (h : ∀ i, (f i).cost+(f i).out.length ≤ c) :
    (gather f xs).cost ≤ loop xs.length c := by
  induction xs with
  | nil => simp [gather,loop]
  | cons i xs ih =>
    have H := h i
    simp only [gather,loop,List.length_cons,Nat.succ_mul] at *
    omega

def partitions (hb : 1 ≤ b) (sz : n ≤ 2^(2^b)) (f : Hashes n k) :=
  let v := profilesJob k b
  let a := gather (fun u => blockRows hb f u (lists sz)) v.out
  Job.mk a.out (a.cost+v.cost)

def partsTime (n k b : ℕ) :=
  loop (2^(k+(k/b+1))) (eachTime n k b+2^(48*k)) + profileTime k b

theorem partitions_ok (hk : 1 ≤ k) (hn : k ≤ n) (hb : 1 ≤ b) (sz : n ≤ 2^(2^b))
    (f : Hashes n k) :
    (partitions hb sz f).out = (automatic n k b hk hn hb sz).val.parts f ∧
    (partitions hb sz f).cost ≤ partsTime n k b := by
  have B : ∀ j, Local n b j (support (lists sz) j) := by
    rw [lists_eq hb]
    exact fun j => (smallHashes n b hb sz j).property
  have H (v) := block_ok hb f v (lists sz) (lists_bound sz) B
  simp only [partitions,profiles_eq]
  constructor
  · simp only [gather_eq,fun v => (H v).1]
    exact congrArg (fun M => (profileList k b).flatMap (fun i =>
      (listChoices M i).val.map (fun c => assign f i hb c))) (lists_eq hb sz)
  · refine Nat.add_le_add ((gather_cap _ _ _ ?_).trans (loop_le (prof_size k b) le_rfl))
      (profile_cost k b)
    intro v
    exact Nat.add_le_add (H v).2.2 (H v).2.1

theorem parts_small : Small (fun x => partsTime x.n x.k (Packing.width x.n)) := by
  have s : Small (fun x => 2^(48*x.k)) := by
    apply dominated (twoK.power 48)
    intro x
    rw [← pow_mul,mul_comm 48]
  have e := ((loop_small s blockStore_small).add sorted_small).add sort_small
  exact (loop_small profile_size (e.add s)).add profile_small

end Hazard.Build.Costed.ScheduleRows
