import PublicTest
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I P J D U O Q E : Type} [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Fintype O] [Fintype Q] [Fintype E]
  {H M T d e : ℕ} {F : Finset (V J)}

structure Coupled (A : Data I P D H) (B : Data O Q E M) (F : Finset (V J)) (U : Type) where
  left : I ↪ J
  right : O ↪ J
  aux : U ↪ J
  bits : (P → Bool) → (Q → Bool) → U → Bool
  hit : ∀ y z, ∃ v ∈ F, v ∘ left = word y ∧ v ∘ right = word z ∧
    v ∘ aux = word (bits (A.report y) (B.report z))
  sound : ∀ y z u, u ∈ F → u ∘ aux = word (bits (A.report y) (B.report z)) →
    (∀ i, form (u ∘ left) (A.rows i) = form (word y) (A.rows i)) ∧
    (∀ i, form (u ∘ right) (B.rows i) = form (word z) (B.rows i))

def Data.blank (A : Data I P D H) (i : I ↪ J) : Scheme I J D (P → Bool) :=
  ⟨i,i.injective,A.report,A.rows,A.integer,fun _ => 0⟩

def raw (A : Data I P D H) (i : I ↪ J) (z : Sample I D T d) := point (A.blank i) z
lemma raw_integral (A : Data I P D H) (i : I ↪ J) (z : Sample I D T d) :
    Integral (raw A i z) :=
  (A.blank i).integral_point (fun _ _ => ⟨0,by simp [Data.blank]⟩) z
lemma raw_size (A : Data I P D H) (i : I ↪ J) (z : Sample I D T d) (hp : 0 < T) (j : J) :
    |raw A i z j| ≤ (rad (Fintype.card D) H T d : ℝ) := by
  simpa only [raw,Data.blank,Pi.zero_apply,sub_zero] using
    extent (A.blank i) A.bound hp z j
lemma raw_score (A : Data I P D H) (i : I ↪ J) (z : Sample I D T d)
    {u v : V J} (hu : ∀ j, u j = 0 ∨ u j = 1) (hv : v ∘ i = word z.1.2)
    (eq : ∀ j, form (u ∘ i) (A.rows j) = form (word z.1.2) (A.rows j)) :
    form u (raw A i z) ≤ form v (raw A i z) := by
  apply rises hu hv
  unfold center
  rw [score_draw,score_draw]
  apply le_of_eq
  congr 1
  · simp [Data.blank,form]
  · apply sum_congr rfl
    intro j _
    simp only [reportRows,form_ext,Data.blank,hv,eq]

variable {A : Data I P D H} {B : Data O Q E M}
namespace Coupled
variable (c : Coupled A B F U)
def swap : Coupled B A F U where
  left := c.right
  right := c.left
  aux := c.aux
  bits := flip c.bits
  hit y z := by
    obtain ⟨v,hv,a,b,m⟩ := c.hit z y
    exact ⟨v,hv,b,a,m⟩
  sound y z u hu eq := (c.sound z y u hu eq).symm

def mass (J D E : Type) [Fintype J] [Fintype D] [Fintype E] (H M T d e : ℕ) :=
  lockSize J D H T d + lockSize J E M T e

def charge (a : Sample I D T d) (b : Sample O E T e) :=
  lockPrice c.aux (fun x => c.bits x (B.report b.1.2)) (mass J D E H M T d e) (A.report a.1.2)

def prices (a : Sample I D T d) (b : Sample O E T e) :=
  c.charge a b + raw A c.left a + raw B c.right b

def slice (d : ℕ) (b : Sample O E T e) : Scheme I J D (P → Bool) :=
  ⟨c.left,c.left.injective,A.report,A.rows,A.integer, fun x =>
    lockPrice c.aux (fun y => c.bits y (B.report b.1.2)) (mass J D E H M T d e) x +
      raw B c.right b⟩

lemma at_slice (a : Sample I D T d) (b : Sample O E T e) :
    point (c.slice d b) a = c.prices a b := by
  ext j
  simp only [point,slice,prices,charge,raw,query,tipped,before,center,draw,
    Data.blank,Pi.add_apply,Pi.zero_apply]
  ring

lemma symmetry (a : Sample I D T d) (b : Sample O E T e) :
    c.swap.prices b a = c.prices a b := by
  have he : c.swap.charge b a = c.charge a b := by
    simp only [charge,lockPrice,swap,flip,mass,add_comm (lockSize J E M T e)]
  rw [prices,he,add_right_comm]; rfl

end Coupled
end
end Astra.Finite
