import LightBins
import RepairRank
namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset
variable {I Q : Type} [Fintype I] [Fintype Q] {s h m q : ℕ}

lemma sparse_bad (hs : 0 < s) (bound : 2^40*m*s ≤ q^2) :
    4^s * (m.choose s * q.choose (14*s) * (14*s)^(16*s)) ≤ q^(16*s) := by
  apply le_of_mul_le_mul_right _ (show 0 < s^s by positivity)
  have he : 4*(4*m)*(4*q)^14*(14*s)^2 ≤ q^16*s := by
    calc
      _ = 841813590016*m*s*q^14*s := by ring
      _ ≤ q^2*q^14*s := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m
          (by decide : 841813590016 ≤ 2^40))).trans bound
      _ = _ := by ring
  calc
    _ = 4^s * (m.choose s * s^s) * (q.choose (14*s) * (14*s)^(14*s)) * (14*s)^(2*s) := by
      conv_lhs => rw [show 16*s=14*s+2*s by omega,pow_add]
      ring
    _ ≤ 4^s*(4*m)^s*(4*q)^(14*s)*(14*s)^(2*s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cheap_choose m s))
        (cheap_choose q (14*s)))
    _ = (4*(4*m)*(4*q)^14*(14*s)^2)^s := by rw [pow_mul,pow_mul]; simp only [mul_pow]
    _ ≤ _ := by rw [pow_mul,← mul_pow]; exact Nat.pow_le_pow_left he _

abbrev Stubs (I : Type) := I × Fin 16
def edges (E : Finset I) : Finset (Stubs I) := E ×ˢ univ
def crowded (I Q : Type) [Fintype I] [Fintype Q] (s : ℕ) :=
  (univ : Finset (subsetsOf I s × subsetsOf Q (14*s))).biUnion fun p =>
    allIn (edges p.1.val) p.2.val

lemma crowded_bound [Nonempty Q] (hs : 0 < s) (bound : 2^40*Fintype.card I*s ≤ Fintype.card Q^2) :
    4^s * (crowded I Q s).card ≤ Fintype.card (Stubs I → Q) := by
  let A := subsetsOf I s × subsetsOf Q (14*s)
  let Y := Stubs I → Q
  let C (a : A) := allIn (edges a.1.val) a.2.val
  let t := Fintype.card Q
  have hc (a : A) : (C a).card*t^(16*s) ≤ (14*s)^(16*s)*Fintype.card Y := by
    have e := box_count (edges a.1.val) a.2.val
    rw [show (edges a.1.val).card = 16*s by
      simp [edges,(mem_powersetCard.mp a.1.property).2,Nat.mul_comm],
      (mem_powersetCard.mp a.2.property).2] at e
    exact e
  have all : (crowded I Q s).card*t^(16*s) ≤ Fintype.card A * ((14*s)^(16*s)*Fintype.card Y) := by
    refine (Nat.mul_le_mul_right _ (card_biUnion_le (s:=univ) (t:=C))).trans ?_
    rw [sum_mul]
    simpa using sum_le_card_nsmul univ (fun a => (C a).card*t^(16*s)) _ (fun a _ => hc a)
  have num : Fintype.card A = (Fintype.card I).choose s * t.choose (14*s) := by
    simp [A,subsetsOf,card_powersetCard,t]
  have up := sparse_bad hs bound
  rw [← num] at up
  have ht : 0 < t := Fintype.card_pos
  apply le_of_mul_le_mul_right _ (show 0 < t^(16*s) by positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ all).trans ?_
  rw [← mul_assoc (Fintype.card A),← mul_assoc,mul_comm (Fintype.card Y)]
  exact Nat.mul_le_mul_right _ up

def Expands (y : Stubs I → Q) (h : ℕ) :=
  ∀ E : Finset I, E.Nonempty → E.card ≤ h → 14*E.card < ((edges E).image y).card

theorem hash_exists (I Q : Type) [Fintype I] [Fintype Q] [Nonempty Q]
    (enough : 14*h ≤ Fintype.card Q) (bound : 2^40*Fintype.card I*h ≤ Fintype.card Q^2) :
    ∃ y : Stubs I → Q, Expands y h := by
  let U := (range h).biUnion fun s => crowded I Q (s+1)
  have he : U.card < Fintype.card (Stubs I → Q) := by
    refine card_biUnion_le.trans_lt (sum_tiny _ Fintype.card_pos h ?_)
    intro s hs
    exact crowded_bound (by omega)
      ((Nat.mul_le_mul_left _ (show s+1 ≤ h by omega)).trans bound)
  have hn : ∃ y, y ∉ U := by
    by_contra! h
    rw [eq_univ_of_forall h,card_univ] at he
    exact lt_irrefl _ he
  obtain ⟨y,hy⟩ := hn
  refine ⟨y,fun E ne small => ?_⟩
  by_contra! crowded'
  obtain ⟨T,ht,hu,hc⟩ := exists_subsuperset_card_eq (subset_univ ((edges E).image y))
    crowded' (by rw [card_univ]; omega)
  have hp := card_pos.mpr ne
  apply hy
  refine mem_biUnion.mpr ⟨E.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp]
  exact mem_biUnion.mpr ⟨(⟨E,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    ⟨T,mem_powersetCard.mpr ⟨hu,hc⟩⟩),mem_univ _,mem_filter.mpr
      ⟨mem_univ _,fun i hi => ht (mem_image_of_mem y hi)⟩⟩


def bins (y : Stubs I → Q) : Groups I Q := fun j =>
  (univ.filter fun i => y i = j).image Prod.fst

lemma bins_mem (y : Stubs I → Q) (i : I) (j : Q) :
    i ∈ bins y j ↔ ∃ k, y (i,k) = j := by
  constructor
  · intro hi
    obtain ⟨⟨a,k⟩,he,rfl⟩ := mem_image.mp hi
    exact ⟨k,(mem_filter.mp he).2⟩
  · rintro ⟨k,rfl⟩
    exact mem_image.mpr ⟨(i,k),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

lemma Hits_eq (y : Stubs I → Q) (E : Finset I) : Hits (bins y) E = (edges E).image y := by
  ext j
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (mem_filter.mp h).2
    obtain ⟨t,ht⟩ := (bins_mem _ _ _).mp (mem_inter.mp hu).1
    exact mem_image.mpr ⟨(u,t),mem_product.mpr ⟨(mem_inter.mp hu).2,mem_univ _⟩,ht⟩
  · intro h
    obtain ⟨⟨i,t⟩,he,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,i,mem_inter.mpr
      ⟨(bins_mem _ _ _).mpr ⟨t,rfl⟩,(mem_product.mp he).1⟩⟩

lemma bins_load (y : Stubs I → Q) (u : I) : (univ.filter fun q => u ∈ bins y q).card ≤ 16 := by
  have he : (univ.filter fun q => u ∈ bins y q) =
      univ.image (fun i => y (u,i)) := by ext; simp [bins_mem]
  rw [he]
  exact card_image_le.trans (by simp)


def solos (G : Groups I Q) (E : Finset I) (i : I) := (univ.filter fun q => G q ∩ E = {i}).card
def Local (G : Groups I Q) (h : ℕ) :=
  ∀ E : Finset I, E.card ≤ h → 12*E.card ≤ ∑ i ∈ E, solos G E i
lemma isolate {y : Stubs I → Q} (exp : Expands y h) : Local (bins y) h := by
  intro E small
  by_cases ne : E.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  let G := bins y
  let H := Hits G E
  have he : 14*E.card < H.card := by rw [show H = _ from Hits_eq y E]; exact exp E ne small
  have deg : ∑ j ∈ H, (G j ∩ E).card ≤ E.card*16 := by
    calc
      _ = ∑ i ∈ E, (H.filter fun j => i ∈ G j).card := by
        have eq (j) : G j ∩ E = E.filter (· ∈ G j) := by ext; simp [and_comm]
        simp only [eq,card_filter]
        rw [sum_comm]
      _ ≤ _ := by
        simpa using sum_le_sum (s:=E) (f:=fun i => (H.filter fun j => i ∈ G j).card)
          (g:=fun _ => 16) fun i _ =>
            (card_le_card (filter_subset_filter _ (subset_univ H))).trans (bins_load y i)
  have enough (j) (hj : j ∈ H) : 2 ≤
      (G j ∩ E).card + ∑ i ∈ E, if G j ∩ E = {i} then 1 else 0 := by
    have non := card_pos.mpr (show (G j ∩ E).Nonempty from (mem_filter.mp hj).2)
    by_cases one : (G j ∩ E).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp one
      have mem : i ∈ E := (mem_inter.mp (show i ∈ G j ∩ E by simp [hi])).2
      have t : 1 ≤ ∑ u ∈ E, if G j ∩ E = {u} then 1 else 0 := by
        have := single_le_sum (s:=E) (f:=fun u => if G j ∩ E = {u} then 1 else 0)
          (fun _ _ => Nat.zero_le _) mem
        dsimp only at this; rwa [if_pos hi] at this
      omega
    · omega
  have w := sum_le_sum enough
  rw [sum_const,smul_eq_mul,sum_add_distrib] at w

  have hi (i) (_ : i ∈ E) : (∑ j ∈ H, if G j ∩ E = {i} then 1 else 0) ≤ solos G E i := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact card_le_card (filter_subset_filter _ (subset_univ H))
  rw [sum_comm (s:=H) (t:=E)] at w
  exact le_trans (by omega) (sum_le_sum hi)

variable {B : Type} [Fintype B] {t : ℕ}
theorem Expands.finer {y : Stubs I → Q} (exp : Expands y h)
    {g : Stubs I → B} (refines : ∀ i j, g i = g j → y i = y j) :
    Expands g h := by
  intro E ne small
  have he : ((edges E).image y).card ≤ ((edges E).image g).card := by
    by_cases empty : IsEmpty Q
    · obtain ⟨i,_⟩ := ne
      exact (empty.false (y (i,0))).elim
    haveI : Nonempty Q := not_isEmpty_iff.mp empty
    let r (b : B) : Q := if e : ∃ i, g i = b then y e.choose else Classical.arbitrary Q
    have er (i) : r (g i) = y i := by
      have ex : ∃ t, g t = g i := ⟨i,rfl⟩
      rw [show r (g i) = y ex.choose by simp [r,ex]]
      exact refines _ _ ex.choose_spec
    have eq : r ∘ g = y := funext er
    have hh := card_image_le (s:=(edges E).image g) (f:=r)
    rwa [image_image,eq] at hh
  exact lt_of_lt_of_le (exp E ne small) he

theorem groups_exist (I : Type) [Fintype I] (ht : 0 < t)
    (enough : 14*h ≤ t) (bound : 2^40*Fintype.card I*h ≤ t^2)
    (space : t + Fintype.card I * 16 / 16384 ≤ q) :
    ∃ G : Groups I (Fin q), (∀ i, (univ.filter fun j => i ∈ G j).card ≤ 16) ∧ Local G h ∧ ∀ i, (G i).card ≤ 16384 := by
  letI : NeZero t := ⟨ht.ne'⟩
  obtain ⟨y,e⟩ := hash_exists I (Fin t) (h:=h) (by simpa) (by simpa)
  obtain ⟨g,f,c⟩ := split_bins (q:=q) y (by simpa [Stubs] using space)
  refine ⟨bins g,bins_load g,isolate (e.finer f),fun i => card_image_le.trans ?_⟩
  convert c i using 2; ext; simp


end
end Astra.Finite.Fixed
