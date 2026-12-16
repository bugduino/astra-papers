import SeedTree
import ReadOutput

/-! No final equality test is necessary on the profile stream.
Each row inherits its budget proof from the recursive generator. -/
namespace Hazard.Build.Costed.ScheduleRows
open Fast Public Direct.Flat Packing Tables BinaryField.Scan
variable {n k b : ℕ}

def asProfile (k b : ℕ) (v : Group k b → Fin (k+1)) :=
  if h : ∑ i, (v i).val ≤ k then some (⟨v,h⟩ : Profile k b) else none

def profilesJob (k b : ℕ) :=
  let v := rawRows k (k/b+1) k
  let a := v.out.attach.map fun z =>
    (⟨z.val,rows_correct _ _ (by rw [← rawRows_eq]; exact z.property)⟩ : Profile k b)
  Job.mk a v.cost

theorem profiles_eq (k b : ℕ) :
    (profilesJob k b).out = profileList k b := by
  let v := Tables.rows k (k/b+1) k
  let f (z : {a // a ∈ v}) : Profile k b := ⟨z.val,rows_correct _ _ z.property⟩
  have E : (profilesJob k b).out = v.attach.map f := by
    apply List.map_injective_iff.mpr (Subtype.val_injective)
    simp [profilesJob,v,f,Function.comp_def,rawRows_eq]
  have F : v.filterMap (asProfile k b) = v.attach.map f := by
    have H (z : {a // a ∈ v}) : asProfile k b z.val = some (f z) := by
      rw [asProfile,dif_pos (rows_correct _ _ z.property)]
    calc
      _ = (v.attach.map Subtype.val).filterMap (asProfile k b) := by simp
      _ = _ := by rw [List.filterMap_map,show asProfile k b ∘ Subtype.val = some ∘ f from funext H,List.filterMap_eq_map]
  have unique : (v.attach.map f).Nodup := by
    apply List.Nodup.map _ (List.nodup_attach.mpr (rows_unique _ _ _))
    exact fun _ _ e => Subtype.ext (congrArg (fun z : Profile k b => z.val) e)
  rw [E]
  change _ = (v.filterMap (asProfile k b)).dedup
  rw [F,unique.dedup]

def profileTime (k b : ℕ) := 2^(k+(k/b+1)) * ((k/b+1)*perLevel k+2)

theorem profile_cost (k b : ℕ) :
    (profilesJob k b).cost ≤ profileTime k b := by
  have H := rawRows_cost k (k/b+1) k
  rw [rawRows_eq] at H
  exact H.trans (Nat.mul_le_mul_right _ (raw_profiles k b))

theorem profile_small : Small (fun x => profileTime x.k (Packing.width x.n)) := by
  have g : Small (fun x => x.k/Packing.width x.n + 1) :=
    dominated (smallK.add (number 1)) (fun _ => Nat.succ_le_succ (Nat.div_le_self _ _))
  have p := ((loop_small (smallK.add (number 1)) (number 1)).add smallK).add (number 14)
  exact profile_size.times ((g.times p).add (number 2))

end Hazard.Build.Costed.ScheduleRows
