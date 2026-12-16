import PairMasks

/-! The representation of the surviving requests uses a fixed order.
Its length is the cardinality used by the greedy threshold. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}

abbrev Rows (a : Case) := Finset (Request (K a))
def listing (a : Case) (r : Rows a) := (allRows a).filter fun z => decide (z ∈ r)
def live (a : Case) (r : Rows a) := series (request a) (listing a r)

theorem listing_length (a : Case) (r : Rows a) : (listing a r).length = r.card := by
  have E : (listing a r).toFinset = r := by ext;simp [listing,allRows_full]
  have D : (listing a r).Nodup := (allRows_unique a).filter _
  rw [← List.toFinset_card_of_nodup D,E]

theorem listing_len (x : Access t compiler) (r : ∀ i, Rows (x i)) :
    Fits t (fun i => (listing (x i) (r i)).length) :=
  (allRows_len.pull x).mono fun _ => List.length_filter_le ..

theorem threshold : Count compiler (fun a => 3^(2*(a.width+1))) := by
  apply (Count.const 3).pow ((Count.const 2).times width_count.succ) (fun _ => by decide)
  apply (liftSmall (Costed.width_exp 4)).mono
  intro i
  rw [show 4*(Packing.width i.param.n+1) = 2*(2*(i.width+1)) from
    (mul_assoc 2 2 (i.width+1)),pow_mul 2 2]
  exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _

variable {r : ∀ i, Rows (x i)} {f : ∀ i, K (x i) → Color}

theorem countLive (h : Runs t (fun i => live (x i) (r i))) :
    Count t (fun i => (r i).card) := by
  simpa only [listing_length] using Runs.length h (listing_len x r)

theorem keep (v : Bool) (h : Runs t (fun i => live (x i) (r i)))
    (u : Runs t (fun i => paint (x i) (f i))) :
    Runs t (fun i => live (x i) ((r i).filter fun z => Greedy.ok (f i) z = v)) := by
  let p (i : I) (z : Request (K (x i))) := decide (Greedy.ok (f i) z = v)
  have L := listing_len x r
  have H : Runs t (fun i => series (request (x i)) ((listing (x i) (r i)).filter (p i))) := by
    apply Runs.select _ h L
    intro J s a z _ w
    exact (matches_program (x:=x.comp a) (r:=z) (f:=fun i => f (a i)) w (u.pull a)).iff
      (Runs.literal (Cell.flag v))
  exact H.cast fun i => by simp [live,listing,List.filter_filter,p,Bool.and_comm]

theorem vote (h : Runs t (fun i => live (x i) (r i)))
    (u : Runs t (fun i => paint (x i) (f i))) :
    Runs t (fun i => Cell.flag (Greedy.enough ((x i).width+1) (r i) (f i))) := by
  have L := countLive (x:=x) (r:=r) h
  have M := countLive (x:=x) (r:=fun i => (r i).filter fun z => Greedy.ok (f i) z = true)
    (keep (x:=x) (r:=r) (f:=f) true h u)
  exact L.le ((threshold.pull x).times M)

def pick (a : Case) (S : Rows a) := Greedy.choose (a.width+1) (letters a) S

theorem pick_program (h : Runs t (fun i => live (x i) (r i))) :
    Runs t (fun i => paint (x i) (pick (x i) (r i))) := by
  apply Runs.getD (a:=fun _ _ => Color.U) _ (plain.pull x)
  apply Runs.find _ (shades_program.pull x) (shades_len.pull x)
  exact fun a z _ w => vote (x:=x.comp a) (r:=fun j => r (a j)) (f:=z) (h.pull a) w

#print axioms pick_program

end Hazard.Machine.Ink
