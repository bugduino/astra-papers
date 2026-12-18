import Gates

namespace Astra
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {d : V I} {f a : Fn I}
  {E B : Finset (V I)} {l : List (Fn I)}

def Supports (E : Finset (V I)) (f : Fn I) : Prop :=
  ∀ x, (∀ y ∈ E, form y x ≤ f x) ∧ ∃ y ∈ E, form y x = f x

def Binary (E : Finset (V I)) : Prop := ∀ y ∈ E, ∀ i, y i = 0 ∨ y i = 1

def Flat (E : Finset (V I)) (d : V I) : Prop :=
  ∀ y ∈ E, ∀ z ∈ E, form y d = form z d

structure Face (E B : Finset (V I)) (d : V I) : Prop where
  sub : B ⊆ E
  ne : B.Nonempty
  flat : Flat B d
  gap : ∀ y ∈ E, y ∉ B → ∀ z ∈ B, form y d < form z d

lemma Supports.ne (h : Supports E f) : E.Nonempty := by
  obtain ⟨y,hy,_⟩ := (h 0).2
  exact ⟨y,hy⟩

lemma Flat.self (hf : Flat E d) (hne : E.Nonempty) : Face E E d :=
  ⟨Subset.rfl,hne,hf,fun _ hy hn => (hn hy).elim⟩

lemma Face.score (hb : Face E B d) (hf : Supports E f) {y} (hy : y ∈ B) :
    form y d = f d := by
  obtain ⟨z,hz,hz'⟩ := (hf d).2
  by_cases h : z ∈ B
  · exact (hb.flat _ hy _ h).trans hz'
  · have hlt := hb.gap _ hz h _ hy
    have := (hf d).1 y (hb.sub hy)
    linarith

lemma Ray.face (hr : Ray d f a) (hs : Supports E f) (hb : Face E B d) :
    Supports B a := by
  intro x
  obtain ⟨r,h⟩ := hr x
  have lower : ∀ y ∈ B, form y x ≤ a x := by
    intro y hy
    have H := (hs (r • d + x)).1 y (hb.sub hy)
    rw [form_add,form_smul,hb.score hs hy,h r le_rfl] at H
    exact le_of_add_le_add_left H
  refine ⟨lower,?_⟩
  obtain ⟨z,hz⟩ := hb.ne
  have bound : ∃ t ≥ r, ∀ y ∈ E, y ∉ B → form y (t • d+x) < f (t • d+x) := by
    obtain ⟨w,_,hw⟩ := E.exists_max_image (fun y => (form y x - a x) / (f d - form y d)) hs.ne
    let t := max r ((form w x - a x) / (f d - form w d)) + 1
    have ht : r ≤ t := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    refine ⟨t,ht,fun y hy hn => ?_⟩
    have hp : 0 < f d - form y d := sub_pos.mpr ((hb.gap _ hy hn _ hz).trans_eq (hb.score hs hz))
    have hh := (div_lt_iff₀ hp).mp
      (lt_of_le_of_lt (hw y hy) (lt_of_le_of_lt (le_max_right r _) (lt_add_one _)))
    rw [form_add,form_smul,h t ht]
    unfold t
    linarith
  obtain ⟨t,ht,he⟩ := bound
  obtain ⟨y,hy,hv⟩ := (hs (t • d+x)).2
  have hym : y ∈ B := by_contra fun hn => (he _ hy hn).ne hv
  rw [form_add,form_smul,hb.score hs hym,h t ht] at hv
  exact ⟨y,hym,add_left_cancel hv⟩

lemma Network.restrict (h : Network l f) (hs : Supports E f) (hb : Face E B d) :
    ∃ k a, Network k a ∧ Supports B a ∧ k.length + hits l d = l.length := by
  obtain ⟨Z,hZ,hf⟩ := h
  obtain ⟨k,Y,hk,hc,hlen⟩ := hZ.push (.empty _ d)
  obtain ⟨a,ha,hr⟩ := hc.read hf
  exact ⟨k,a,⟨Y,hk,ha⟩,hr.face hs hb,hlen⟩

def axis (i : I) (s : ℝ) : V I := fun j => if i = j then s else 0
@[simp] lemma axis_apply (i : I) (s : ℝ) (w : V I) :
    form w (axis i s) = w i * s := by simp [form,axis]

lemma majority (h : Binary E) (he : E.Nonempty) (i : I) :
    ∃ B s, (s = 1 ∨ s = -1) ∧ Face E B (axis i s) ∧
      E.card ≤ 2 * B.card ∧ ∀ y ∈ B, ∀ z ∈ B, y i = z i := by
  let L := E.filter (fun y => y i = 0)
  let H := E.filter (fun y => ¬ y i = 0)
  have size : L.card + H.card = E.card :=
    filter_card_add_filter_neg_card_eq_card (s:=E) _
  have pos := card_pos.mpr he
  have hz : ∀ y ∈ L, y i = 0 := fun _ hy => (mem_filter.mp hy).2
  have ho : ∀ y ∈ H, y i = 1 := fun y hy =>
    (h _ (mem_filter.mp hy).1 i).resolve_left (mem_filter.mp hy).2
  by_cases hh : L.card ≤ H.card
  · refine ⟨H,1,.inl rfl,⟨filter_subset _ _,card_pos.mp (by omega),?_,?_⟩,by omega,?_⟩
    · intro y hy z hz'
      simp [ho _ hy,ho _ hz']
    · intro y hy hn z hz'
      have hzero : y i = 0 := by_contra fun h' => hn (mem_filter.mpr ⟨hy,h'⟩)
      simp [hzero,ho _ hz']
    · exact fun y hy z hz' => (ho _ hy).trans (ho _ hz').symm
  · refine ⟨L,-1,.inr rfl,⟨filter_subset _ _,card_pos.mp (by omega),?_,?_⟩,by omega,?_⟩
    · intro y hy z hz'
      simp [hz _ hy,hz _ hz']
    · intro y hy hn z hz'
      have hone := (h y hy i).resolve_left fun h' => hn (mem_filter.mpr ⟨hy,h'⟩)
      simp [hone,hz _ hz']
    · exact fun y hy z hz' => (hz _ hy).trans (hz _ hz').symm

lemma no_gates (h : Network [] f) (hs : Supports E f) : E.card ≤ 1 := by
  obtain ⟨Z,hZ,hf⟩ := h
  cases hZ
  obtain ⟨w,_,a,ha,rfl⟩ := hf
  rw [mem_bot] at ha
  subst a
  have heq : ∀ y ∈ E, y = w := by
    intro y hy
    ext i
    have hp := (hs (axis i 1)).1 y hy
    have hn := (hs (axis i (-1))).1 y hy
    simp at hp hn
    linarith
  exact card_le_one.mpr fun y hy z hz => (heq y hy).trans (heq z hz).symm

end
end Astra
