import BitScans
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

lemma incr {k N : ℕ} (h : width k ≤ N) : Call N .plus (encode k) [true] (encode (k+1)) := by
  rw [←enc1]; exact call _ h (one ((wpos k).trans h))

lemma strictSum (k : ℕ) (f g : ℕ → ℕ) (h : ∀ i, 0 < g i) :
    (∑ i ∈ range (k+1),f i) + 1 ≤ ∑ i ∈ range (k+1), (f i+g i) := by
  rw [sum_add_distrib]
  exact Nat.add_le_add_left ((show 1 ≤ g 0 from h 0).trans (item g (Nat.succ_pos k))) _
def search (g : ℕ → ℕ) (j : ℕ) :=
  if j = 0 then 0 else Nat.findGreatest (fun i => g i ≠ 0) (j-1)
lemma search_step (g : ℕ → ℕ) (j : ℕ) :
    search g (j+1) = if g j = 0 then search g j else j := by
  cases j with
  | zero => simp [search]
  | succ j =>
    simp only [search,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [Nat.findGreatest_succ]; split <;> simp_all
lemma Sim.last {n p : Code} (a : Works n) (b : Works p) : Works (.last n p) := by
  intro N v r w
  let k := n.run v
  let g := fun j => p.run (j::v)
  let f := fun j => p.time (j::v)
  let C := fun j => (width k+width (g j)+1)^2
  have t := strictSum k f C (fun _ => Nat.pow_pos (Nat.succ_pos _))
  change n.time v + ∑ j ∈ range (k+1), (f j+C j) ≤ N at w
  obtain ⟨i,u,l⟩ := a N v r (by omega)
  have e : width k ≤ N := (fitsTime n v).trans (by omega)
  have s (j) (hj : j < k+1) := (wmono (Nat.le_of_lt_succ hj)).trans e
  obtain ⟨j,o,m⟩ := sweep (searchStep (Exec N p) (words v)) (search g) f s (by
    intro j hj
    have q := (item f hj).trans (show ∑ j ∈ range (k+1),f j ≤ N by omega)
    obtain ⟨x,y,z⟩ := b N (j::v) (r.cons (s _ hj)) q
    refine ⟨x,⟨_,y,?_⟩,z⟩
    rw [search_step]; simp only [zeros,g]
    split <;> rfl)
  have eq : search g (k+1) = Nat.findGreatest (fun j => g j ≠ 0) k := by simp [search]
  rw [eq,show search g 0 = 0 by rfl,enc0] at o
  refine ⟨i+j+1,?_,?_⟩
  · rw [Exec,Code.run]; exact ⟨_,_,_,_,u,incr e,o,rfl⟩
  · change _ ≤ 2*(n.time v+∑ j ∈ range (k+1), (f j+C j)); omega

lemma Sim.total {n p : Code} (a : Works n) (b : Works p) : Works (.total n p) := by
  intro N v r w
  let k := n.run v
  let g := fun j => p.run (j::v)
  let f := fun j => p.time (j::v)
  let A := fun j => ∑ i ∈ range j, g i
  let C := fun _ : ℕ => (width k+width (A (k+1))+1)^2
  have z : width (A (k+1)) ≤ N := (fitsTime _ _).trans w
  have t := strictSum k f C (fun _ => Nat.pow_pos (Nat.succ_pos _))
  change n.time v + ∑ j ∈ range (k+1), (f j+C j) ≤ N at w
  obtain ⟨i,u,l⟩ := a N v r (by omega)
  have e : width k ≤ N := (fitsTime n v).trans (by omega)
  have s (j) (hj : j < k+1) := (wmono (Nat.le_of_lt_succ hj)).trans e
  obtain ⟨j,o,m⟩ := sweep (sumStep N (Exec N p) (words v)) A f s (by
    intro j hj
    have q := (item f hj).trans (show ∑ j ∈ range (k+1),f j ≤ N by omega)
    obtain ⟨x,y,b⟩ := b N (j::v) (r.cons (s _ hj)) q
    have aj : A j ≤ A (k+1) := sum_le_sum_of_subset_of_nonneg
      (range_mono hj.le) (fun _ _ _ => Nat.zero_le _)
    have eq : A (j+1) = A j + g j := sum_range_succ ..
    rw [eq]
    exact ⟨x,⟨_,y,call .plus ((wmono aj).trans z) ((wmono (item g hj)).trans z)⟩,b⟩)
  rw [show A 0 = 0 by simp [A],enc0] at o
  refine ⟨i+j+1,?_,?_⟩
  · rw [Exec,Code.run]; exact ⟨_,_,_,_,u,incr e,o,rfl⟩
  · change _ ≤ 2*(n.time v+∑ j ∈ range (k+1), (f j+C j)); omega
end PriceTime.Binary
