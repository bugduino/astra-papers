import Width
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset

/-! Online list matching, the deterministic part of the list lemma in Section 8. -/
namespace Comparison.Lists
open Finset
variable {I B H : Type} [Fintype B] [DecidableEq H] [DecidableEq I]
  {L : I → B → H} {r s : ℕ} {p q U V : Finset I} {z : I → B}

def nb (L : I → B → H) (U : Finset I) : Finset H :=
  U.biUnion fun i => univ.image (L i)

omit [DecidableEq I] in
theorem mem_nb {a} : a ∈ nb L U ↔ ∃ i ∈ U, ∃ b, L i b = a := by
  simp [nb]

omit [DecidableEq I] in
theorem nb_mono (L : I → B → H) (h : U ⊆ V) : nb L U ⊆ nb L V := by
  intro a ha
  obtain ⟨i,hi,b,hb⟩ := mem_nb.mp ha
  exact mem_nb.mpr ⟨i,h hi,b,hb⟩

def takeHole (L : I → B → H) (z : I → B) (i : I) := L i (z i)
def free (L : I → B → H) (p : Finset I) (z : I → B) (U : Finset I) :=
  nb L U \ p.image (takeHole L z)

structure Good (L : I → B → H) (r : ℕ) (p : Finset I) (z : I → B) : Prop where
  inj : Set.InjOn (takeHole L z) p
  avail : ∀ U, Disjoint U p → U.card ≤ r → U.card ≤ (free L p z U).card

structure Expand (L : I → B → H) (r s : ℕ) : Prop where
  pos : 0 < r
  small : ∀ U : Finset I, U.card ≤ r → U.card ≤ (nb L U).card
  large : ∀ U : Finset I, r ≤ U.card → U.card ≤ 2*r → s + U.card < (nb L U).card

theorem Good.erase (h : Good L r p z) (hq : q ⊆ p) : Good L r q z := by
  refine ⟨h.inj.mono hq,fun U hu hr => ?_⟩
  let f := takeHole L z
  have ha := h.avail (U \ p) sdiff_disjoint (le_trans (card_le_card sdiff_subset) hr)
  have he : ((U ∩ p).image f).card = (U ∩ p).card :=
    card_image_iff.mpr (h.inj.mono (show U ∩ p ⊆ p from inter_subset_right))
  have hd : Disjoint (free L p z (U \ p)) ((U ∩ p).image f) := by
    refine disjoint_left.mpr fun a hx hy => (mem_sdiff.mp hx).2 ?_
    exact image_subset_image inter_subset_right hy
  have hi : free L p z (U \ p) ∪ (U ∩ p).image f ⊆ free L q z U := by
    intro a hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hb,hc⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨nb_mono L sdiff_subset hb, fun ht => hc (image_subset_image hq ht)⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hiU,hip⟩ := mem_inter.mp hi
      refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨i,hiU,z i,rfl⟩, ?_⟩
      intro hx
      obtain ⟨j,hj,hj'⟩ := mem_image.mp hx
      have e : j = i := h.inj (hq hj) hip hj'
      exact disjoint_left.mp hu hiU (e ▸ hj)
  have hc := card_le_card hi
  rw [card_union_of_disjoint hd,he] at hc
  exact (card_sdiff_add_card_inter U p).symm.le.trans ((Nat.add_le_add_right ha _).trans hc)

theorem submod (L : I → B → H) (p : Finset I) (z : I → B) (U V : Finset I) :
    (free L p z (U ∪ V)).card + (free L p z (U ∩ V)).card ≤
      (free L p z U).card + (free L p z V).card := by
  have eu : free L p z (U ∪ V) ⊆ free L p z U ∪ free L p z V := by
    intro a ha
    obtain ⟨hn,ho⟩ := mem_sdiff.mp ha
    obtain ⟨i,hi,b,hb⟩ := mem_nb.mp hn
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_nb.mpr ⟨i,hi,b,hb⟩,ho⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_nb.mpr ⟨i,hi,b,hb⟩,ho⟩)
  have ei : free L p z (U ∩ V) ⊆ free L p z U ∩ free L p z V := by
    intro a ha
    obtain ⟨hn,ho⟩ := mem_sdiff.mp ha
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨nb_mono L inter_subset_left hn,ho⟩,
      mem_sdiff.mpr ⟨nb_mono L inter_subset_right hn,ho⟩⟩
  exact (add_le_add (card_le_card eu) (card_le_card ei)).trans
    (card_union_add_card_inter _ _).le

omit [DecidableEq I] in
theorem Expand.strict (ex : Expand L r s) (hs : p.card ≤ s)
    (hu : r ≤ U.card) (hu' : U.card ≤ 2*r) : U.card < (free L p z U).card := by
  have h := ex.large U hu hu'
  have hc := card_le_card_sdiff_add_card (s := nb L U) (t := p.image (takeHole L z))
  have hi := card_image_le (s := p) (f := takeHole L z)
  unfold free
  omega

def Tight (L : I → B → H) (r : ℕ) (p : Finset I) (z : I → B) (U : Finset I) :=
  Disjoint U p ∧ U.card ≤ r ∧ (free L p z U).card = U.card

theorem tight_union (ex : Expand L r s) (h : Good L r p z) (hs : p.card ≤ s)
    (hu : Tight L r p z U) (hv : Tight L r p z V) : Tight L r p z (U ∪ V) := by
  have hd := disjoint_union_left.mpr ⟨hu.1, hv.1⟩
  have hi := h.avail (U ∩ V) (Disjoint.mono_left inter_subset_left hu.1)
    ((card_le_card inter_subset_left).trans hu.2.1)
  have hh := submod L p z U V
  rw [hu.2.2,hv.2.2,← card_union_add_card_inter U V] at hh
  have hx : (free L p z (U ∪ V)).card ≤ (U ∪ V).card := by omega
  have hy : (U ∪ V).card ≤ r := by
    by_contra hneg
    have h2 := card_union_le U V
    have hu' := hu.2.1
    have hv' := hv.2.1
    exact (not_lt_of_ge hx) (ex.strict hs (le_of_not_ge hneg) (by omega))
  exact ⟨hd,hy,hx.antisymm (h.avail _ hd hy)⟩

variable [Fintype I]

/-- A largest tight set excluding the next pigeon contains every such
set. Its free neighbors are precisely the holes that must be protected. -/
theorem protect (ex : Expand L r s) (h : Good L r p z) (hs : p.card ≤ s)
    (i : I) (hi : i ∉ p) :
    ∃ b, L i b ∉ p.image (takeHole L z) ∧
      ∀ V, Tight L r p z V → i ∉ V → L i b ∉ free L p z V := by
  classical
  let T := (univ : Finset I).powerset.filter (fun U : Finset I => Tight L r p z U ∧ i ∉ U)
  have he : T.Nonempty := ⟨∅,by simp [T,Tight,free,nb]⟩
  obtain ⟨U,hu,hmax⟩ := T.exists_max_image card he
  obtain ⟨ht,hni⟩ := (mem_filter.mp hu).2
  have hr : U.card < r := by
    by_contra hn
    have hu' := ht.2.1
    have hh := ex.strict (U := U) (z := z) hs (le_of_not_gt hn) (by omega)
    exact (ne_of_lt hh) ht.2.2.symm
  have ha := h.avail (insert i U) (by simp [hi,ht.1]) (by simpa [hni] using hr)
  rw [card_insert_of_not_mem hni,← ht.2.2] at ha
  obtain ⟨a,ha,ha'⟩ := not_subset.mp (show ¬ free L p z (insert i U) ⊆ free L p z U from
    fun hsub => not_lt_of_ge (card_le_card hsub) ha)
  obtain ⟨hnb,hocc⟩ := mem_sdiff.mp ha
  obtain ⟨j,hj,b,hb⟩ := mem_nb.mp hnb
  rcases mem_insert.mp hj with rfl | hj
  · refine ⟨b,hb.symm ▸ hocc,fun V hv hv' hmem => ?_⟩
    have he := tight_union ex h hs ht hv
    have hin : U ∪ V ∈ T := mem_filter.mpr ⟨by simp,he,by simp [hni,hv']⟩
    have hu' := eq_of_subset_of_card_le subset_union_left (hmax _ hin)
    have hsub : V ⊆ U := hu'.symm ▸ (show V ⊆ U ∪ V from subset_union_right)
    apply ha'
    rw [← hb]
    exact mem_sdiff.mpr ⟨nb_mono L hsub (mem_sdiff.mp hmem).1,(mem_sdiff.mp hmem).2⟩
  · exact (ha' (mem_sdiff.mpr ⟨mem_nb.mpr ⟨j,hj,b,hb⟩,hocc⟩)).elim

theorem Good.ask (h : Good L r p z) (ex : Expand L r s) (hs : p.card ≤ s)
    (i : I) (hi : i ∉ p) :
    ∃ b, Good L r (insert i p) (Function.update z i b) := by
  obtain ⟨b,hb,hb'⟩ := protect ex h hs i hi
  let z' := Function.update z i b
  let a := L i b
  have he : (insert i p).image (takeHole L z') = insert a (p.image (takeHole L z)) := by
    rw [image_insert]
    have hh : takeHole L z' i = a := by simp [z',takeHole,a]
    rw [hh]
    congr 1
    exact image_congr fun j hj => by
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      simp [takeHole,z',ne]
  refine ⟨b,card_image_iff.mp ?_,fun U hu hr => ?_⟩
  · rw [he,card_insert_of_not_mem hb, card_insert_of_not_mem hi,card_image_iff.mpr h.inj]
  · have hiU : i ∉ U := fun hx => disjoint_left.mp hu hx (mem_insert_self _ _)
    have hd := Disjoint.mono_right (subset_insert i p) hu
    have ha := h.avail U hd hr
    have hf : free L (insert i p) z' U = (free L p z U).erase a := by
      unfold free
      rw [he]
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [hf]
    by_cases hh : (free L p z U).card = U.card
    · rw [erase_eq_of_not_mem (hb' U ⟨hd,hr,hh⟩ hiU)]
      exact ha
    · by_cases hmem : a ∈ free L p z U
      · rw [card_erase_of_mem hmem]
        omega
      · rwa [erase_eq_of_not_mem hmem]

def collision (L : I → B → H) (z : I → B) (a : I × I) :=
  a.1 ≠ a.2 ∧ takeHole L z a.1 = takeHole L z a.2

def Varies (L : I → B → H) := ∀ i a, ∃ b, L i b ≠ a

omit [Fintype I] [Fintype B] [DecidableEq H] in
theorem no_answer (hv : Varies L) (inj : Set.InjOn (takeHole L z) p) (i j : I)
    (h : ∀ w, Agrees p z w → collision L w (i,j)) : False := by
  obtain ⟨hne,he⟩ := h z fun _ _ => rfl
  change i ≠ j at hne
  by_cases hi : i ∈ p
  · by_cases hj : j ∈ p
    · exact hne (inj hi hj he)
    · obtain ⟨b,hb⟩ := hv j (takeHole L z i)
      have hh := (h (Function.update z j b) fun t ht => by
        have ne : t ≠ j := fun e => hj (e ▸ ht)
        simp [ne]).2
      exact hb (by simpa [takeHole,hne] using hh.symm)
  · obtain ⟨b,hb⟩ := hv i (takeHole L z j)
    have hh := (h (Function.update z i b) fun t ht => by
      have ne : t ≠ i := fun e => hi (e ▸ ht)
      simp [ne]).2
    exact hb (by simpa [takeHole,Ne.symm hne] using hh)

theorem avoid [Nonempty B] (hv : Varies L) (ex : Expand L r s)
    (w : Win (collision L) s p z) (h : Good L r p z) : False := by
  induction w with
  | done _ a hvalid => exact no_answer hv h.inj a.1 a.2 hvalid
  | erase _ hq _ ih => exact ih (h.erase hq)
  | ask i hi nxt ih =>
    have hs := (nxt (Classical.arbitrary B)).size
    rw [card_insert_of_not_mem hi] at hs
    obtain ⟨b,hb⟩ := h.ask ex (Nat.le_of_succ_le hs) i hi
    exact ih b hb

variable [Fintype H]

omit [Fintype B] [DecidableEq I] [DecidableEq H] in
theorem total (L : I → B → H) (hk : Fintype.card H < Fintype.card I) (z : I → B) :
    ∃ a, collision L z a := by
  by_contra hn
  refine not_le.mpr hk (Fintype.card_le_of_injective (takeHole L z) ?_)
  intro i j he
  exact by_contradiction fun h => hn ⟨(i,j),h,he⟩

theorem hard [Nonempty B] (hv : Varies L) (ex : Expand L r s)
    (hk : Fintype.card H < Fintype.card I) : s < width (total L hk) := by
  by_contra! h
  obtain ⟨z,hz⟩ := width_spec (total L hk)
  refine avoid hv ex (hz.weaken h) ⟨by simp,fun U _ hu => ?_⟩
  simpa [free] using ex.small U hu

end Comparison.Lists
