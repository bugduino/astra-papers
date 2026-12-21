import FixedRows
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α β : Type} {Γ : Ctx α} {Δ : Ctx β} {g : β → α}
  {I B : α → Type} [∀ x, Radix (I x)] [∀ x, Fintype (I x)]
  [∀ x, Radix (B x)] {a b t : α → ℕ}

lemma Fast.paired (u : Fast Γ a) (v : Fast Γ b) : Fast Γ (fun x => Nat.pair (a x) (b x)) := by
  apply ((u.lt v).select ((v.mul v).add u) (((u.mul u).add u).add v)).congr
  intro x; unfold Nat.pair; by_cases h : a x < b x <;> simp [h]

def LiveSet (Γ : Ctx α) (S : ∀ x, Finset (I x)) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, I (g y),
    Fast Δ (fun y => Radix.key _ (i y)) → Test Δ (fun y => i y ∈ S (g y))
variable {S : ∀ x, Finset (I x)} {i : ∀ x, I x}

omit [∀ x, Fintype (I x)] in
lemma LiveSet.extend (h : LiveSet Γ S) (e : Ext Γ Δ g) :
    LiveSet Δ (fun z => S (g z)) := by
  intro γ Ξ k f; exact h (e.comp f)
lemma LiveSet.count (h : LiveSet Γ S) (d : Domain Γ I) :
    Fast Γ (fun x => (S x).card) := by
  have eq (x) : (S x).card = ∑ j : I x, if j ∈ S x then 1 else 0 := by
    simp [←card_filter]
  simp only [eq]
  apply d.natSum
  intro β Δ g e j k
  apply (Fast.congr (h e j k))
  intro y; by_cases hu : j y ∈ S (g y) <;> simp [hu]
lemma LiveSet.rank (h : LiveSet Γ S) (d : Domain Γ I)
    (k : Fast Γ (fun x => Radix.key _ (i x))) :
    Fast Γ (fun x => indexAt (Radix.key _) (S x) (i x)) := by
  unfold indexAt
  refine LiveSet.count ?_ d
  intro β Δ g e j r
  exact ((h e j r).and (r.lt (e.fast k))).iff fun _ => by simp only [mem_filter]

variable [∀ x, DecidableEq (B x)] {f : ∀ x, I x → B x}

lemma sameBin {y : ∀ x, B x} (d : Domain Γ I) (b : Domain Γ B)
    (u : Fast Γ (fun x => Radix.key _ (f x))) (v : Fast Γ (fun x => Radix.key _ (y x))) :
    LiveSet Γ (fun x => bin (f x) (y x)) := by
  intro β Δ g e j k
  have w := Fast.entry (v:=fun z => f (g z)) (i:=j) (e.fast u) k (e.fast d.length)
    (e.small d.bound) (e.fast b.length)
  apply (w.eq (e.fast v)).iff
  intro z; rw [(Radix.inj _).eq_iff]; simp [bin]

def pairSum {B : Type} [Radix B] [Fintype B] (n : B → ℕ) (key : ℕ) :=
  ∑ y, ∑ j ∈ range (n y + 1), if Nat.pair (Radix.key B y) j < key then 1 else 0

lemma slot_eq {I B : Type} [Fintype I] [Fintype B] [Radix I] [Radix B] [DecidableEq B]
    {t q : ℕ} (ht : 0 < t) (f : I → B) (hq : Fintype.card B + Fintype.card I / t ≤ q) (i : I) :
    (orderedBins ht f hq i).val = pairSum (fun y => (bin f y).card / t)
      (Nat.pair (Radix.key _ (f i)) (sequenceNo f i / t)) := by
  let key := fun z : Chunk t f => Nat.pair (Radix.key _ z.1) z.2.val
  change indexAt key univ (address f t i) = _
  rw [indexAt,card_filter,Fintype.sum_sigma]
  unfold pairSum
  apply sum_congr rfl
  intro y _
  rw [←Fin.sum_univ_eq_sum_range]
  rfl

theorem labelTime [∀ x, Fintype (B x)] {q : α → ℕ}
    (ht : ∀ x, 0 < t x) (hq : ∀ x, Fintype.card (B x) + Fintype.card (I x) / t x ≤ q x)
    (d : Domain Γ I) (w : Domain Γ B) (u : Fast Γ (fun x => Radix.key _ (f x)))
    (v : Fast Γ (fun x => Radix.key _ (i x))) (z : Fast Γ t) :
    Fast Γ (fun x => (orderedBins (ht x) (f x) (hq x) (i x)).val) := by
  have l := Fast.entry (v:=f) (i:=i) u v d.length d.bound w.length
  have r := (sameBin (f:=f) (y:=fun x => f x (i x)) d w u l).rank (i:=i) d v
  have k := l.paired (r.div z)
  simp only [slot_eq,pairSum]
  apply w.natSum
  intro β Δ g e y sy
  have bh := sameBin (f:=fun a => f (g a)) (y:=y) (d.extend e) (w.extend e) (e.fast u) sy
  have h := (bh.count (d.extend e)).div (e.fast z)
  have s : Small Δ (fun a => (bin (f (g a)) (y a)).card / t (g a)) := by
    apply (e.small d.bound).mono
    intro a; rw [rsize]; exact (Nat.div_le_self _ _).trans (card_le_univ _)
  apply h.total s
  have c := ((sy.lift _).paired (Fast.counter s)).lt ((e.fast k).lift _)
  apply (Fast.congr c)
  intro j
  unfold sequenceNo; split <;> rename_i hh <;> simp [hh]
#print axioms labelTime
end
end PriceTime
