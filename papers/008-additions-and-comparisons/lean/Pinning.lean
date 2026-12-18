import Assemble
import Mathlib.Combinatorics.Pigeonhole

namespace Astra
noncomputable section
open Classical Finset Submodule
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
def word (x : I → Bool) : V I := fun i => if x i then 1 else 0
def signs (x : I → Bool) : V I := fun i => if x i then 1 else -1

lemma word_inj : Function.Injective (word (I:=I)) := by
  intro x y he
  ext i
  have hh := congrFun he i
  cases hx : x i <;> cases hy : y i <;> simp [word,hx,hy] at hh ⊢

lemma pin_bound {u : V B} (hb : ∀ i, u i = 0 ∨ u i = 1)
    (b : B → Bool) (hn : u ≠ word b) : form u (signs b) < form (word b) (signs b) := by
  have he : ∃ j, u j ≠ word b j := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨j,hj⟩ := he
  apply sum_lt_sum
  · intro i _
    rcases hb i with hi|hi <;> cases ht : b i <;> simp [signs,word,ht,hi]
  · refine ⟨j,mem_univ _,?_⟩
    rcases hb j with hi|hi <;> cases ht : b j <;> simp [signs,word,ht,hi] at hj ⊢

def pinned (F : Finset (V J)) (q : B → J) (b : B → Bool) :=
  F.filter fun v => v ∘ q = word b

lemma pin_face {F : Finset (V J)} (hb : Binary F) {q : B → J} {b : B → Bool}
    (hne : (pinned F q b).Nonempty) :
    Face F (pinned F q b) (extend q (signs b)) := by
  refine ⟨filter_subset _ _,hne,?_,?_⟩
  · intro y hy z hz
    change (form y ∘ extend q) (signs b) = (form z ∘ extend q) (signs b)
    rw [form_extend,form_extend,(mem_filter.mp hy).2,(mem_filter.mp hz).2]
  · intro y hy hn z hz
    change (form y ∘ extend q) (signs b) < (form z ∘ extend q) (signs b)
    rw [form_extend,form_extend,(mem_filter.mp hz).2]
    exact pin_bound (fun i => hb y hy (q i)) _ (fun h => hn (mem_filter.mpr ⟨hy,h⟩))

variable {F : Finset (V J)} {p : I → J} {g ell R t : ℕ}

lemma Binary.projected (hb : Binary F) {G : Finset (V J)} (hsub : G ⊆ F) (p : I → J) :
    Binary (project p G) := by
  intro y hy i
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact hb _ (hsub hw) (p i)

lemma big_fiber {C : Type} [Fintype C] [Nonempty C] (f : (I → Bool) → C)
    (cap : Fintype.card C * 2^(t+R) ≤ 2^Fintype.card I) :
    ∃ c, 2^(t+R) ≤ (univ.filter fun x => f x = c).card := by
  have h : (univ : Finset C).card * 2^(t+R) ≤ (univ : Finset (I → Bool)).card := by
    simpa [Fintype.card_fun] using cap
  obtain ⟨c,_,hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f:=f) (fun _ _ => mem_univ _) univ_nonempty h
  exact ⟨c,hc⟩

/-- Pinning a header and reports exposes a large fiber. Extra assignment
bits, including a nonunique extension, disappear under the projection. -/
theorem report_face {C : Type} [Fintype C] [Nonempty C]
    (binary : Binary F) (report : (I → Bool) → C)
    (cap : Fintype.card C * 2^(t+R) ≤ 2^Fintype.card I)
    (q : B → J) (header : C → B → Bool)
    (realized : ∀ x, word x ∈ project p (pinned F q (header (report x))))
    (D : Set (V I))
    (checks : ∀ c, ∀ d ∈ D, Flat (project p (pinned F q (header c))) d)
    (sparse : Obstruction D g ell R) (he : 0 < ell) (hr : 0 < R)
    (budget : ell * R ≤ g) : Nonempty (HardFace F p g ell R t) := by
  obtain ⟨c,hc⟩ := big_fiber report cap
  let G := pinned F q (header c)
  have size : 2^(t+R) ≤ (project p G).card := by
    refine hc.trans (card_le_card_of_injOn word ?_ word_inj.injOn)
    intro x hx
    have hh := realized x
    rw [(mem_filter.mp hx).2] at hh
    exact hh
  have ne : G.Nonempty := by
    obtain ⟨y,hy⟩ := card_pos.mp ((pow_pos (by decide : 0 < (2:ℕ)) _).trans_le size)
    obtain ⟨z,hz,_⟩ := mem_image.mp hy
    exact ⟨z,hz⟩
  have face := pin_face binary ne
  exact ⟨⟨G,_,D,face,binary.projected face.sub p,size,checks c,sparse,he,hr,budget⟩⟩

#print axioms report_face
end
end Astra
