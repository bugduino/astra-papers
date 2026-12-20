import Coupled
namespace Astra.Finite.Coupled
noncomputable section
open Classical Finset
variable {I P J D U O Q E : Type} [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Fintype O] [Fintype Q] [Fintype E]
  {H M T d e : ℕ} {F : Finset (V J)}
  {A : Data I P D H} {B : Data O Q E M} (c : Coupled A B F U)

lemma near (hp : 0 < T) (a : Sample I D T d) (b : Sample O E T e) :
    Within (c.prices a b) (c.charge a b)
      (rad (Fintype.card D) H T d + (rad (Fintype.card E) M T e:ℝ)) := by
  intro j
  simp only [prices,Pi.add_apply,add_assoc,add_sub_cancel_left]
  exact (abs_add_le _ _).trans (add_le_add (raw_size _ _ _ hp _) (raw_size _ _ _ hp _))

lemma best (hb : Binary F) (hp : 0 < T) (a : Sample I D T d) (b : Sample O E T e)
    {u v : V J} (hu : u ∈ F) (hv : v ∈ F) (l : v ∘ c.left = word a.1.2)
    (r : v ∘ c.right = word b.1.2)
    (m : v ∘ c.aux = word (c.bits (A.report a.1.2) (B.report b.1.2))) :
    form u (c.prices a b) ≤ form v (c.prices a b) := by
  by_cases good : u ∘ c.aux = word (c.bits (A.report a.1.2) (B.report b.1.2))
  · obtain ⟨hl,hr⟩ := c.sound _ _ u hu good
    have hu' := hb u hu
    simp only [prices,score_add]
    refine add_le_add (add_le_add ?_ (raw_score A c.left a hu' l hl))
      (raw_score B c.right b hu' r hr)
    simp only [charge,lockPrice,score_scale,form_ext,m,good,le_refl]
  · have gap := pin_unit (fun j => hb u hu (c.aux j)) _ good
    have hu' := (abs_le.mp (bound_score (hb u hu) (c.near hp a b))).2
    have hv' := (abs_le.mp (bound_score (hb v hv) (c.near hp a b))).1
    have less : form u (c.charge a b) + mass J D E H M T d e ≤ form v (c.charge a b) := by
      rw [charge,lockPrice,score_scale,score_scale,form_ext,form_ext,m]
      simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left gap
        (Nat.cast_nonneg (α:=ℝ) (mass J D E H M T d e))
    simp only [mass,lockSize,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at less
    linarith

lemma exposed (hb : Binary F) (hp : 0 < T) (b : Sample O E T e)
    {opt : Fn J} (hs : Supports F opt) : Exposes (c.slice d b) F opt T d := by
  intro a y z f
  obtain ⟨v,hv,l,r,m⟩ := c.hit y b.1.2
  refine ⟨v,hv,l,fun w => ?_⟩
  rw [at_slice]
  obtain ⟨u,hu,top⟩ := (hs (c.prices ((a,y),z,f,w) b)).2
  exact le_antisymm (top.symm.le.trans (c.best hb hp _ _ hu hv l r m)) ((hs _).1 _ hv)

lemma sliced {cap h : ℕ} (hb : Binary F) (b : Sample O E (grid cap) e)
    (far : Apart (nullspace A.rows) h) (hl : h ≤ Fintype.card I) (hd : d ≤ cap) :
    Test (c.slice d b) F cap d h := by
  obtain ⟨v,hv,_⟩ := c.hit (fun _ => false) b.1.2
  obtain ⟨opt,hs⟩ := support_exists (show F.Nonempty from ⟨v,hv⟩)
  exact ⟨hb,⟨opt,hs,c.exposed hb (grid_pos _) b hs⟩,far,hl,hd⟩

#print axioms sliced
end
end Astra.Finite.Coupled
