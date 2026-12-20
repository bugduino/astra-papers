import WalkRepair
namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset Astra.Walk

abbrev Segment := Fin 9 → LongPort
abbrev Bits (i : ℕ) := Path (Node i) LongPort 9
def units := 2^14986
def pieces := 2^123*units
def boxes := 3*pieces
def cutoff := 2^72*units
abbrev Labels (i : ℕ) := Fin 10 × (Node i × Fin boxes)
def dist (i : ℕ) := 2^(84*i)*units
lemma segment_count : Fintype.card Segment = 2^134*units := by
  rw [Fintype.card_fun,long_card,Fintype.card_fin,← pow_mul,units,← pow_add]
lemma whole (i : ℕ) : Fintype.card (Bits i) = 2^134*dist i := by
  rw [Fintype.card_prod,node_card,segment_count,dist,mul_left_comm]
lemma number (i : ℕ) : Fintype.card (Labels i) = 30*2^123*dist i := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,node_card,Fintype.card_fin]
  unfold boxes pieces dist; ring
lemma pos (i : ℕ) : 0 < dist i := by unfold dist units; positivity

theorem table : ∃ G : Groups Segment (Fin boxes),
    (∀ i, occ G i ≤ 16) ∧ Local G cutoff ∧
    ∀ i, (G i).card ≤ 16384 := by
  have up : 0 < units := by unfold units; positivity
  apply groups_exist _ (t:=pieces)
  · unfold pieces; positivity
  · unfold cutoff pieces; omega
  · rw [segment_count]; unfold cutoff pieces; exact le_of_eq (by ring)
  · rw [segment_count]; unfold boxes pieces; omega

def fixed (i : ℕ) : Groups (Bits i) (Labels i) := allGroups table.choose (long i)
lemma capacity (i : ℕ) (j : Labels i) : (fixed i j).card ≤ 16384 :=
  (cell_card table.choose (stage (long i) 9 j.1) j.2.1 j.2.2).trans (table.choose_spec.2.2 j.2.2)

theorem repair (i : ℕ) : Peel (fixed i) 160 100 (dist i) := by
  refine peel_walk _ _ table.choose_spec.2.1 ?_ table.choose_spec.1 (long_gap i) (whole i).ge
  rw [segment_count,cutoff]; exact le_of_eq (by ring)
#print axioms repair
end
end Astra.Finite.Fixed
