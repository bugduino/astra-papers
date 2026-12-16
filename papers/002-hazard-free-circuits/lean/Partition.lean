import Cuts
import Colors
import HazardFPT

/-!
The initial public partition in Section 5. Only the first hash depends on
Alice. Given this hash, all refinement data are chosen by Bob alone.
-/
namespace Hazard.Packing
open Classical Finset
noncomputable section

variable {n k b : ℕ}

def loadAt {I J : Type} [DecidableEq J] (f : I → J) (S : Finset I) (j : J) :=
  (S.filter fun i => f i = j).card

theorem loads {I J : Type} [DecidableEq J] [Fintype J] (f : I → J) (S : Finset I) :
    ∑ j, loadAt f S j = S.card := by
  simpa [loadAt] using sum_card_fiberwise_eq_card_filter S univ f

theorem batch {I : Type} {S : Finset I} {f : I → ℕ} (h : Set.InjOn f (↑S : Set I))
    (hb : 0 < b) (t : ℕ) : loadAt (fun x => f x / b) S t ≤ b := by
  have hh : Set.InjOn (fun i => f i % b) (↑(S.filter (fun x => f x / b = t)) : Set I) := by
    intro x hx y hy he
    obtain ⟨sx,ex⟩ := mem_filter.mp hx
    obtain ⟨sy,ey⟩ := mem_filter.mp hy
    apply h sx sy
    have ax := Nat.div_add_mod (f x) b
    have ay := Nat.div_add_mod (f y) b
    rw [ex] at ax
    rw [ey] at ay
    dsimp at he
    omega
  unfold loadAt
  refine (card_le_card_of_injOn _ (t := range b) ?_ hh).trans (card_range _).le
  exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hb)

abbrev Group (k b : ℕ) := Fin (k/b+1)
def coarse (b : ℕ) (f : Fin n → Fin k) (x : Fin n) : Group k b :=
  ⟨(f x).val/b, Nat.lt_succ_of_le (Nat.div_le_div_right (f x).isLt.le)⟩

theorem coarse_bound {S : Finset (Fin n)} {f : Fin n → Fin k}
    (h : Set.InjOn f (↑S : Set _)) (hb : 0 < b) (t : Group k b) :
    loadAt (coarse b f) S t ≤ b := by
  have hi : Set.InjOn (fun x => (f x).val) (↑S : Set _) :=
    fun _ hx _ hy e => h hx hy (Fin.ext e)
  apply le_trans _ (batch hi hb t.val)
  apply card_le_card
  intro i hi
  obtain ⟨a,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨a,congrArg Fin.val e⟩

/-- A small group needs no second hash. Extra outputs need not be used. -/
def Local (n b v : ℕ) (H : Finset (Fin n → Fin (v+1))) : Prop :=
  H.card ≤ 2^(48*v) ∧
  ∀ S : Finset (Fin n), S.card = v →
    ∃ h ∈ H, ∀ t, loadAt (fun x => (h x).val/b) S t ≤ b

theorem local_maps (hb : 0 < b) (hn : n ≤ 2^(2^b)) (v : ℕ) :
    ∃ H, Local n b v H := by
  by_cases light : v ≤ b
  · refine ⟨{fun _ => 0},?_,?_⟩
    · simp [Nat.one_le_pow]
    · intro S hs
      exact ⟨_,mem_singleton_self _,fun _ => (card_filter_le _ _).trans (hs.le.trans light)⟩
  have pos : 0 < v := by omega
  obtain ⟨c,F,rng,hF,good⟩ := Hash.first_hash (Fin n) (2^b) v
    (by simpa using hn) (Nat.pow_pos (by decide)) pos
  obtain ⟨G,hG,g⟩ := Hash.square_hash v (2^c) pos (by omega)
  obtain ⟨H,hH,perf⟩ := Hash.compose_family (w := v) (F := F) good g
  let up (f : Fin n → Fin v) := fun i => (f i).castSucc
  refine ⟨H.image up,?_,?_⟩
  · have step : G.card ≤ 2^(32*v) := by
      have hh := (Nat.le_mul_of_pos_right G.card
        (show 0 < (36*v)^6 from Nat.pow_pos (Nat.mul_pos (by decide) pos))).trans hG
      rw [pow_mul]
      exact hh.trans (Nat.pow_le_pow_left (by decide) _)
    have val : v ≤ 2^v := Nat.lt_two_pow_self.le
    have vv : v^2 ≤ 2^(v+v) := by rw [sq,pow_add]; exact Nat.mul_le_mul val val
    have a1 : 2*(v^2*2^b) ≤ 2^(1+(v+v+b)) := by
      rw [pow_add,pow_one,pow_add _ (v+v)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ vv)
    have a2 : 4*v^2 ≤ 2^(2+(v+v)) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ vv
    refine card_image_le.trans (hH.trans (Nat.mul_le_mul (hF.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left a1 _) a2)) step |>.trans ?_))
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro S hs
    obtain ⟨h,hh,inj⟩ := perf S hs.le
    exact ⟨up h,mem_image_of_mem _ hh,fun t => batch
      (f := fun i => (h i).val) (fun _ hx _ hy e => inj hx hy (Fin.ext e)) hb t⟩

abbrev Profile (k b : ℕ) := {v : Group k b → Fin (k+1) // ∑ i, (v i).val ≤ k}

private theorem geometric (k : ℕ) :
    ∑ i : Fin (k+1), 2^(k-i.val) ≤ (2:ℕ)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ,pow_succ _ (k+1)]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    omega

/-- Count vectors by weighting each coordinate v by 2^(k-v). -/
theorem profiles (k b : ℕ) : Fintype.card (Profile k b) ≤ 2^(k + (k/b+1)) := by
  let J := Group k b
  let f (_i : J) (v : Fin (k+1)) := (2:ℕ)^(k-v.val)
  let W (v : J → Fin (k+1)) := ∏ i, f i (v i)
  let S : Finset (J → Fin (k+1)) := univ.filter fun v => ∑ i, (v i).val ≤ k
  have hc : S.card = Fintype.card (Profile k b) := (Fintype.card_subtype _).symm
  have low (v : J → Fin (k+1)) (h : v ∈ S) :
      2^((k/b+1)*k) ≤ 2^k * W v := by
    have le := (mem_filter.mp h).2
    have eq : ∑ i, ((v i).val + (k - (v i).val)) = (k/b+1)*k := by
      have hh (i : J) : (v i).val + (k - (v i).val) = k := by omega
      simp only [hh,sum_const,card_univ,J,Group,Fintype.card_fin,smul_eq_mul]
    rw [sum_add_distrib] at eq
    unfold W f
    rw [prod_pow_eq_pow_sum,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← hc]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^((k/b+1)*k) from Nat.pow_pos (by decide))
  calc
    _ = ∑ _v ∈ S, 2^((k/b+1)*k) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ v ∈ S, 2^k * W v := sum_le_sum low
    _ ≤ ∑ v, 2^k * W v := sum_le_sum_of_subset (subset_univ _)
    _ = 2^k * ∏ i, ∑ v, f i v := by rw [← mul_sum,Fintype.prod_sum]
    _ ≤ 2^k * ∏ _i : J, 2^(k+1) :=
      Nat.mul_le_mul_left _ (prod_le_prod' fun _ _ => geometric k)
    _ = _ := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_add,← pow_add]
      congr 1
      ring

def profileOf (a : Fin n → Group k b) (S : Finset (Fin n)) (h : S.card ≤ k) :
    Profile k b :=
  ⟨fun i => ⟨loadAt a S i,Nat.lt_succ_of_le ((card_filter_le _ _).trans h)⟩,
    (loads a S).le.trans h⟩

abbrev Parts (v : Profile k b) := Σ i : Group k b, Fin ((v.val i).val / b + 1)

theorem parts_count (v : Profile k b) (hb : 0 < b) :
    Fintype.card (Parts v) ≤ k/b + 1 + k/b := by
  have h : ∑ i, (v.val i).val/b ≤ k/b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [mul_comm,mul_sum]
    exact (sum_le_sum (fun i _ => Nat.mul_div_le (v.val i).val b)).trans v.2
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,Group,smul_eq_mul,mul_one]
  rw [add_comm _ (k/b+1)]
  exact Nat.add_le_add_left h _

abbrev Maps (n : ℕ) := (v : ℕ) → Finset (Fin n → Fin (v+1))
abbrev Choices (H : Maps n) (v : Profile k b) :=
  (i : Group k b) → ↥(H (v.val i).val)

theorem choices_count (H : Maps n) (hH : ∀ v, Local n b v (H v))
    (v : Profile k b) : Fintype.card (Choices H v) ≤ 2^(48*k) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  apply le_trans (b := ∏ i, (2:ℕ)^(48*(v.val i).val))
  · exact prod_le_prod' fun i _ => (hH _).1
  rw [prod_pow_eq_pow_sum,← mul_sum]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ v.2)

def divide (a : Fin n → Group k b) {H : Maps n} {v : Profile k b}
    (c : Choices H v) (x : Fin n) : Parts v :=
  ⟨a x,⟨((c (a x)).val x).val/b, Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.le_of_lt_succ ((c (a x)).val x).isLt))⟩⟩

theorem alice (f : Fin n → Fin k) (S : Finset (Fin n))
    (inj : Set.InjOn f (↑S : Set _)) (hb : 0 < b)
    {H : Maps n} {v : Profile k b} (c : Choices H v) (t : Parts v) :
    loadAt (divide (coarse b f) c) S t ≤ b := by
  apply le_trans _ (coarse_bound inj hb t.fst)
  apply card_le_card
  intro i hi
  obtain ⟨s,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨s,congrArg Sigma.fst e⟩

theorem bob (a : Fin n → Group k b) (S : Finset (Fin n)) (H : Maps n)
    (hH : ∀ v, Local n b v (H v)) (v : Profile k b)
    (eq : ∀ i, loadAt a S i = (v.val i).val) :
    ∃ c : Choices H v, ∀ t, loadAt (divide a c) S t ≤ b := by
  choose h mem small using fun i => (hH _).2 (S.filter fun x => a x = i) (eq i)
  let c : Choices H v := fun i => ⟨h i,mem i⟩
  refine ⟨c,?_⟩
  rintro ⟨i,t⟩
  apply le_trans _ (small i t.val)
  apply card_le_card
  intro x hx
  obtain ⟨s,e⟩ := mem_filter.mp hx
  have he : a x = i := congrArg Sigma.fst e
  subst i
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨s,rfl⟩,congrArg
    (fun z : Parts v => z.snd.val) e⟩

/-- Only legal words have to be able to send a message. The other
side is retained for every branch, including unrealizable messages. -/
theorem talk {J : Type} [Fintype J] {I : Type} {R : Req I} {B : Finset (E I)}
    {C q : ℕ} (who : Bool) (P : J → Word I → Prop)
    (bound : Fintype.card J ≤ q)
    (all : ∀ w, R who w → ∃ j, P j w)
    (branch : ∀ j, Can B (fun v w => R v w ∧ (v = who → P j w)) C) :
    Can B R (q*(C+1)+1) := by
  by_cases h : Nonempty J
  · have msg (w : Word I) : ∃ j, R who w → P j w := by
      by_cases hw : R who w
      · obtain ⟨j,e⟩ := all w hw
        exact ⟨j,fun _ => e⟩
      exact ⟨Classical.choice h,fun hr => False.elim (hw hr)⟩
    choose f hf using msg
    apply Can.limit _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) 1)
    apply reveal who f
    intro j
    apply (branch j).weaken
    intro v w hw
    refine ⟨hw.1,?_⟩
    intro e
    subst v
    rw [← hw.2 rfl]
    exact hf w hw.1
  · apply Can.limit _ (Nat.le_add_left 1 _)
    apply can_con (!who)
    intro v w hw
    cases v <;> cases who <;> try rfl
    all_goals obtain ⟨j,_⟩ := all w hw; exact (h ⟨j⟩).elim

def Fixed (e : E (Fin n)) (k b : ℕ) {A : Type} [DecidableEq A]
    (hash : Bool → Fin n → Fin k) (p : Fin n → A) : Req (Fin n) :=
  fun v w => Root e k v w ∧ Set.InjOn (hash v) ↑(stars w) ∧ ∀ a, loadAt p (stars w) a ≤ b

def partitionCost (k b C : ℕ) :=
  2^(k+(k/b+1)) * (2^(48*k) * (C+1)+1+1)+1

theorem partitioned (e : E (Fin n)) (hash : Bool → Fin n → Fin k) (hb : 0 < b)
    (hn : n ≤ 2^(2^b)) (C : ℕ)
    (inner : ∀ (A : Type) [Fintype A] [DecidableEq A], Fintype.card A ≤ k/b+1+k/b →
      ∀ p : Fin n → A, Can ∅ (Fixed e k b hash p) C) :
    Can ∅ (fun v w => Root e k v w ∧ Set.InjOn (hash v) ↑(stars w))
      (partitionCost k b C) := by
  let a := coarse b (hash true)
  choose H hH using local_maps hb hn
  apply talk false (fun v : Profile k b => fun w => ∀ i, loadAt a (stars w) i = (v.val i).val)
    (profiles k b)
  · intro w hw
    exact ⟨profileOf a _ hw.1.1,fun _ => rfl⟩
  intro v
  apply talk false (fun c : Choices H v => fun w => ∀ t, loadAt (divide a c) (stars w) t ≤ b)
    (choices_count H hH v)
  · intro w hw
    exact bob a _ H hH v (hw.2 rfl)
  intro c
  apply (inner (Parts v) (parts_count v hb) (divide a c)).weaken
  intro s w hw
  refine ⟨hw.1.1.1,hw.1.1.2,?_⟩
  cases s
  · exact hw.2 rfl
  · exact alice _ _ hw.1.1.2 hb c

def hashLimit (n k : ℕ) := (2*(k^2*(2*n)))^2 * (4*k^2) * 2^(36*k)

/-- Injectivity is selected separately by the two speakers. A position
can be starred on both sides without increasing either side's budget. -/
theorem packaged (e : E (Fin n)) (hk : 0 < k) (le : k ≤ n) (hb : 0 < b)
    (hn : n ≤ 2^(2^b)) (C : ℕ)
    (inner : ∀ (A : Type) [Fintype A] [DecidableEq A], Fintype.card A ≤ k/b+1+k/b →
      ∀ hash : Bool → Fin n → Fin k, ∀ p : Fin n → A, Can ∅ (Fixed e k b hash p) C) :
    Can ∅ (Root e k) (exchange (hashLimit n k) (partitionCost k b C)) := by
  obtain ⟨L,F,⟨lo,_⟩,hF,good⟩ := Hash.perfect_hash n k hk le
  have sm : L ≤ 2*n := by
    have := Nat.lt_two_pow_self (n := L-1)
    omega
  have size : Fintype.card ↥F ≤ hashLimit n k := by
    rw [Fintype.card_coe]
    apply hF.trans
    unfold hashLimit
    gcongr
  let P (f : ↥F) (w : Word (Fin n)) := Set.InjOn f.val ↑(stars w)
  have pick (w : Word (Fin n)) (hw : (stars w).card ≤ k) : ∃ f, P f w := by
    obtain ⟨f,hf,hi⟩ := good _ hw
    exact ⟨⟨f,hf⟩,hi⟩
  unfold exchange
  apply talk true P size (fun w h => pick w h.1)
  intro f
  apply talk false P size (fun w h => pick w h.1.1)
  intro g
  let hash := fun t : Bool => if t then f.val else g.val
  apply (partitioned e hash hb hn C (fun A _ _ h => inner A h hash)).weaken
  intro v w h
  refine ⟨h.1.1,?_⟩
  cases v
  · exact h.2 rfl
  · exact h.1.2 rfl

#print axioms profiles
#print axioms packaged

end
end Hazard.Packing
