import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Coordinate exposure of a binary expression of finite supports.
The path of signs can be adaptive. The tree may be the unfolding of a DAG.
There is no bound on the real coordinates of a leaf.
-/
namespace FaceDepth
noncomputable section
open Classical Finset
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Cloud (n : ℕ) := Finset (Vec n)
abbrev Dir (n : ℕ) := Fin n × Bool

def score (p : Dir n) (x : Vec n) : ℝ :=
  if p.2 then x p.1 else -(x p.1)

theorem score_add (p : Dir n) (x y : Vec n) :
    score p (x+y) = score p x + score p y := by
  simp only [score, Pi.add_apply]
  split <;> ring

def face (p : Dir n) (A : Cloud n) : Cloud n :=
  A.filter fun x => ∀ y ∈ A, score p y ≤ score p x

@[simp] theorem face_mem (p : Dir n) (A : Cloud n) (x : Vec n) :
    x ∈ face p A ↔ x ∈ A ∧ ∀ y ∈ A, score p y ≤ score p x :=
  mem_filter

theorem face_subset (p : Dir n) (A : Cloud n) : face p A ⊆ A :=
  fun _ h => (face_mem .. |>.mp h).1

def expose (A : Cloud n) : List (Dir n) → Cloud n
  | [] => A
  | p :: ps => face p (expose A ps)

theorem expose_subset (A : Cloud n) (ps : List (Dir n)) : expose A ps ⊆ A := by
  induction ps with
  | nil => exact Subset.rfl
  | cons p ps ih => exact Subset.trans (face_subset p _) ih

def pair (A B : Cloud n) : Cloud n :=
  (A ×ˢ B).image fun t => t.1 + t.2

@[simp] theorem pair_mem (A B : Cloud n) (z : Vec n) :
    z ∈ pair A B ↔ ∃ x ∈ A, ∃ y ∈ B, x+y=z := by
  simp [pair, Finset.mem_image, and_assoc]

theorem expose_pair (A B : Cloud n) (ps : List (Dir n)) :
    expose (pair A B) ps = pair (expose A ps) (expose B ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [expose, ih]
    generalize expose A ps = U
    generalize expose B ps = V
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hm⟩ := (face_mem ..).mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := (pair_mem ..).mp hz
      refine (pair_mem ..).mpr ⟨x, (face_mem ..).mpr ⟨hx,?_⟩, y,
        (face_mem ..).mpr ⟨hy,?_⟩, rfl⟩
      · intro w hw
        have h := hm (w+y) ((pair_mem ..).mpr ⟨w,hw,y,hy,rfl⟩)
        simpa only [score_add, add_le_add_iff_right] using h
      · intro w hw
        have h := hm (x+w) ((pair_mem ..).mpr ⟨x,hx,w,hw,rfl⟩)
        simpa only [score_add, add_le_add_iff_left] using h
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := (pair_mem ..).mp hz
      obtain ⟨hx,mx⟩ := (face_mem ..).mp hx
      obtain ⟨hy,my⟩ := (face_mem ..).mp hy
      refine (face_mem ..).mpr ⟨(pair_mem ..).mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
      intro w hw
      obtain ⟨a,ha,b,hb,rfl⟩ := (pair_mem ..).mp hw
      rw [score_add,score_add]
      exact add_le_add (mx a ha) (my b hb)


theorem survivors {A B : Cloud n} (sub : A ⊆ B)
    {x : Vec n} (hx : x ∈ A) (ps : List (Dir n)) (hx' : x ∈ expose B ps) :
    x ∈ expose A ps ∧ expose A ps ⊆ expose B ps := by
  induction ps with
  | nil => exact ⟨hx,sub⟩
  | cons p ps ih =>
    obtain ⟨h0,h1⟩ := (face_mem ..).mp hx'
    obtain ⟨h2,h3⟩ := ih h0
    refine ⟨(face_mem ..).mpr ⟨h2, fun w hw => h1 w (h3 hw)⟩, ?_⟩
    intro w hw
    obtain ⟨hw,hw'⟩ := (face_mem ..).mp hw
    exact (face_mem ..).mpr ⟨h3 hw, fun y hy => le_trans (h1 y hy) (hw' x h2)⟩

theorem expose_union (A B : Cloud n) (ps : List (Dir n)) :
    expose (A ∪ B) ps ⊆ expose A ps ∪ expose B ps := by
  intro x hx
  rcases mem_union.mp (expose_subset _ _ hx) with ha | hb
  · exact mem_union_left _ (survivors (subset_union_left ..) ha ps hx).1
  · exact mem_union_right _ (survivors (subset_union_right ..) hb ps hx).1

def separated (d : ℕ) (A : Cloud n) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d ≤ (univ.filter fun i => x i ≠ y i).card

theorem sep_sub {d : ℕ} {A B : Cloud n} (s : separated d B) (h : A ⊆ B) :
    separated d A :=
  fun x hx y hy => s x (h hx) y (h hy)

def alive (A : Cloud n) : ℕ := if 1 < A.card then 1 else 0

theorem alive_le (A : Cloud n) : alive A ≤ 1 := by unfold alive; split <;> omega
theorem alive_zero (A : Cloud n) (h : A.card ≤ 1) : alive A = 0 :=
  if_neg (not_lt.mpr h)

theorem agree (A : Cloud n) (p : Dir n) (x y : Vec n)
    (hx : x ∈ face p A) (hy : y ∈ face p A) : x p.1 = y p.1 := by
  obtain ⟨xh,xm⟩ := (face_mem ..).mp hx
  obtain ⟨yh,ym⟩ := (face_mem ..).mp hy
  have he := le_antisymm (ym x xh) (xm y yh)
  unfold score at he
  split at he <;> simpa using he

theorem pair_survival {d : ℕ} (hd : d ≤ n) (A : Cloud n)
    (s : separated d A) (h2 : A.card ≤ 2) (sign : Fin n → Bool) :
    (∑ i, alive (face (i,sign i) A)) ≤ (n-d) * alive A := by
  by_cases trivial : A.card ≤ 1
  · have zero (i : Fin n) : alive (face (i, sign i) A) = 0 :=
      alive_zero _ ((card_le_card (face_subset ..)).trans trivial)
    simp [zero]
  have ha := lt_of_not_ge trivial
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ha
  have ht : A = {x,y} := by
    exact Eq.symm (eq_of_subset_of_card_le
      (insert_subset hx (singleton_subset_iff.mpr hy)) (by simpa [ne] using h2))
  have gap := s x hx y hy ne
  have hcount : (univ.filter fun i => x i = y i).card +
      (univ.filter fun i => x i ≠ y i).card = n := by
    have hc := card_sdiff_add_card_eq_card (filter_subset (fun i => x i = y i) univ)
    have hset : univ \ (univ.filter fun i => x i = y i) =
        univ.filter (fun i => x i ≠ y i) := by ext i; simp
    rw [hset,card_univ,Fintype.card_fin] at hc
    exact (add_comm ..).trans hc
  rw [show alive A = 1 from if_pos ha, mul_one]
  calc
    _ ≤ ∑ i, if x i = y i then (1:ℕ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact alive_le _
      · rename_i hne
        have hc : (face (i,sign i) A).card ≤ 1 := by
          refine card_le_one.mpr ?_
          intro w hw z hz
          have ha' := face_subset _ _ hw
          have hb' := face_subset _ _ hz
          rw [ht] at ha' hb'
          have he : w i = z i := agree _ _ _ _ hw hz
          simp only [mem_insert, mem_singleton] at ha' hb'
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> first | rfl | contradiction | exact (hne he.symm).elim
        exact le_of_eq (alive_zero _ hc)
    _ ≤ n-d := by rw [sum_boole]; simp only [Nat.cast_id]; omega


inductive Shape (n : ℕ) where
  | leaf (x : Vec n)
  | node (add : Bool) (left right : Shape n)

def depth : Shape n → ℕ
  | .leaf _ => 0
  | .node _ l r => max (depth l) (depth r) + 1

def points : Shape n → Cloud n
  | .leaf x => {x}
  | .node add l r => if add then pair (points l) (points r) else points l ∪ points r

theorem points_ne (T : Shape n) : (points T).Nonempty := by
  induction T with
  | leaf x => exact singleton_nonempty x
  | node b l r hl hr =>
    obtain ⟨x,hx⟩ := hl
    obtain ⟨y,hy⟩ := hr
    simp only [points]
    split
    · exact ⟨x+y, (pair_mem ..).mpr ⟨x,hx,y,hy,rfl⟩⟩
    · exact ⟨x, mem_union_left _ hx⟩

theorem sep_translate {d : ℕ} {A B : Cloud n} (s : separated d B)
    (z : Vec n) (h : ∀ x ∈ A, x+z ∈ B) : separated d A := by
  intro x hx y hy hne
  have hs := s (x+z) (h x hx) (y+z) (h y hy) (by simpa)
  simpa only [Pi.add_apply, ne_eq, add_left_inj] using hs

theorem sep_children {d : ℕ} {l r : Shape n} {b : Bool}
    (s : separated d (points (.node b l r))) :
    separated d (points l) ∧ separated d (points r) := by
  simp only [points] at s
  split at s
  · obtain ⟨x,hx⟩ := points_ne l
    obtain ⟨y,hy⟩ := points_ne r
    constructor
    · exact sep_translate s y fun w hw => (pair_mem ..).mpr ⟨w,hw,y,hy,rfl⟩
    · exact sep_translate s x fun w hw => (pair_mem ..).mpr ⟨x,hx,w,hw,add_comm ..⟩
  · exact ⟨sep_sub s (subset_union_left ..), sep_sub s (subset_union_right ..)⟩

def live (T : Shape n) (ps : List (Dir n)) := alive (expose (points T) ps)

theorem one_step {d : ℕ} (hd : d ≤ n) {l r : Shape n} {b : Bool}
    (s : separated d (points (.node b l r))) (ps : List (Dir n))
    (sign : Fin n → Bool) :
    (∑ i, live (.node b l r) ((i,sign i)::ps)) ≤
    (n-d) * live (.node b l r) ps + d * (live l ps + live r ps) := by
  let A := expose (points (.node b l r)) ps
  by_cases small : A.card ≤ 2
  · exact le_add_right (pair_survival hd A (sep_sub s (expose_subset ..)) small sign)
  have hlive : live (.node b l r) ps = 1 :=
    if_pos (show 1 < A.card by omega)
  have child : 1 ≤ live l ps + live r ps := by
    by_contra! h
    have hl : (expose (points l) ps).card ≤ 1 := by
      by_contra! h'
      have h'' : live l ps = 1 := if_pos h'
      omega
    have hr : (expose (points r) ps).card ≤ 1 := by
      by_contra! h'
      have h'' : live r ps = 1 := if_pos h'
      omega
    apply small
    simp only [A,points]
    split
    · rw [expose_pair]
      unfold pair
      apply le_trans card_image_le
      rw [card_product]
      exact (Nat.mul_le_mul hl hr).trans (by decide)
    · apply (card_le_card (expose_union ..)).trans
      exact (card_union_le ..).trans (Nat.add_le_add hl hr)
  rw [hlive, mul_one]
  calc
    _ ≤ ∑ _i : Fin n, (1:ℕ) := sum_le_sum fun _ _ => alive_le _
    _ = n-d + d*1 := by simp; omega
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left d child) (n-d)

def total (sign : List (Dir n) → Fin n → Bool)
    (f : List (Dir n) → ℕ) : ℕ → ℕ
  | 0 => f []
  | t+1 => total sign (fun ps => ∑ i, f ((i, sign ps i) :: ps)) t

theorem total_le {sign : List (Dir n) → Fin n → Bool}
    {f g : List (Dir n) → ℕ} (h : ∀ ps, f ps ≤ g ps) (t : ℕ) :
    total sign f t ≤ total sign g t := by
  induction t generalizing f g with
  | zero => exact h _
  | succ t ih => exact ih fun _ => sum_le_sum fun _ _ => h _

theorem total_add (sign : List (Dir n) → Fin n → Bool)
    (f g : List (Dir n) → ℕ) (t : ℕ) :
    total sign (fun ps => f ps + g ps) t = total sign f t + total sign g t := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [total, sum_add_distrib]
    apply ih

theorem total_scale (sign : List (Dir n) → Fin n → Bool)
    (a : ℕ) (f : List (Dir n) → ℕ) (t : ℕ) :
    total sign (fun ps => a * f ps) t = a * total sign f t := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [total, ← mul_sum]
    apply ih


theorem total_zero (sign : List (Dir n) → Fin n → Bool) (t : ℕ) :
    total sign (fun _ => 0) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [total, sum_const_zero] using ih

theorem total_step {d : ℕ} (hd : d ≤ n) {l r : Shape n} {b : Bool}
    (s : separated d (points (.node b l r))) (t : ℕ)
    (sign : List (Dir n) → Fin n → Bool) :
    total sign (live (.node b l r)) (t+1) ≤
    (n-d) * total sign (live (.node b l r)) t +
       d * (total sign (live l) t + total sign (live r) t) := by
  simp only [total]
  refine le_trans (total_le (fun ps => one_step hd s ps (sign ps)) t) ?_
  simp only [total_add, total_scale, le_refl]

theorem survival_bound {d : ℕ} (hd : d ≤ n) {T : Shape n} (s : separated d (points T))
    (t : ℕ) (sign : List (Dir n) → Fin n → Bool) :
    2^t * total sign (live T) t ≤ 4^(depth T) * (2*n-d)^t := by
  induction t generalizing T with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, total]
    exact (alive_le _).trans (one_le_pow₀ (by decide))
  | succ t ih =>
    cases T with
    | leaf x =>
      have hz : live (.leaf x) = fun _ => 0 := by
        funext ps
        apply alive_zero
        refine (card_le_card (expose_subset ..)).trans ?_
        simp [points]
      simp only [hz,total_zero,mul_zero,Nat.zero_le]
    | node b l r =>
      let N := Shape.node b l r
      let h := max (depth l) (depth r)
      let C := 4^h * (2*n-d)^t
      obtain ⟨hl,hr⟩ := sep_children s
      have hN : 2^t * total sign (live N) t ≤ 4 * C := by
        simpa only [N,depth,h,C,pow_succ,mul_assoc,mul_comm,mul_left_comm] using ih s
      have hL : 2^t * total sign (live l) t ≤ C :=
        (ih hl).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      have hR : 2^t * total sign (live r) t ≤ C :=
        (ih hr).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
      have eq : 2*n-d = 2*(n-d)+d := by omega
      calc
        _ ≤ 2^(t+1) * ((n-d) * total sign (live N) t +
               d * (total sign (live l) t + total sign (live r) t)) :=
            Nat.mul_le_mul_left _ (total_step hd s t sign)
        _ = 2*((n-d)*(2^t*total sign (live N) t) +
            d*(2^t*total sign (live l) t + 2^t*total sign (live r) t)) := by ring
        _ ≤ 2*((n-d)*(4*C) + d*(C+C)) := by gcongr
        _ = 4^depth N * (2*n-d)^(t+1) := by
          change _ = 4^(h+1) * _
          rw [pow_succ (2*n-d)]
          dsimp [C]
          rw [eq]
          ring

theorem total_lower (sign : List (Dir n) → Fin n → Bool)
    {Inv : List (Dir n) → ℕ → Prop} (root : Inv [] 0)
    (step : ∀ ps k, Inv ps k → ∀ i, Inv ((i,sign ps i)::ps) (k+1))
    (f : List (Dir n) → ℕ) (t c : ℕ) (h : ∀ ps, Inv ps t → c ≤ f ps) :
    n^t * c ≤ total sign f t := by
  induction t generalizing f c with
  | zero => simpa only [pow_zero,one_mul] using h [] root
  | succ t ih =>
    rw [pow_succ,mul_assoc]
    simp only [total]
    apply ih
    intro ps hp
    calc
      _ = ∑ _i : Fin n, c := by simp
      _ ≤ _ := sum_le_sum fun i _ => h _ (step ps _ hp i)

def binary (F : Cloud n) : Prop := ∀ x ∈ F, ∀ i, x i = 0 ∨ x i = 1

theorem both_sides {F : Cloud n} (hf : binary F) (i : Fin n) :
    F.card ≤ (face (i,false) F).card + (face (i,true) F).card := by
  refine le_trans ?_ (card_union_le ..)
  apply card_le_card
  intro x hx
  rcases hf x hx i with he|he
  · apply mem_union_left
    refine (face_mem ..).mpr ⟨hx,fun y hy => ?_⟩
    rcases hf y hy i with hy'|hy' <;> simp [score,he,hy']
  · apply mem_union_right
    refine (face_mem ..).mpr ⟨hx,fun y hy => ?_⟩
    rcases hf y hy i with hy'|hy' <;> simp [score,he,hy']

def vote (F : Cloud n) (ps : List (Dir n)) (i : Fin n) : Bool :=
  decide ((face (i,false) (expose F ps)).card ≤ (face (i,true) (expose F ps)).card)

theorem vote_step {F : Cloud n} (hf : binary F) (ps : List (Dir n)) (i : Fin n) :
    (expose F ps).card ≤ 2*(expose F ((i,vote F ps i)::ps)).card := by
  have hh := both_sides (F := expose F ps) (fun x hx => hf x ((expose_subset ..) hx)) i
  simp only [expose,vote]
  by_cases h : (face (i,false) (expose F ps)).card ≤ (face (i,true) (expose F ps)).card
  · rw [decide_eq_true h]
    omega
  · rw [decide_eq_false h]
    omega


def objective (w x : Vec n) := ∑ i, w i * x i

def unit (p : Dir n) : Vec n := fun i =>
  if p.1 = i then if p.2 then 1 else -1 else 0

theorem unit_eq (p : Dir n) (x : Vec n) : objective (unit p) x = score p x := by
  simp [objective,unit,score,ite_mul]

theorem perturb (p : Dir n) (t : ℝ) (w x : Vec n) :
    objective (fun i => t * unit p i + w i) x =
      t * score p x + objective w x := by
  rw [← unit_eq]
  simp only [objective, add_mul, mul_assoc, sum_add_distrib, mul_sum]

def covers (A B : Cloud n) : Prop :=
  ∀ (w : Vec n) (x : Vec n), x ∈ B → ∃ y ∈ A, objective w x ≤ objective w y

theorem covers_score {A B : Cloud n} (ab : covers A B) (p : Dir n) (x : Vec n)
    (hx : x ∈ B) : ∃ y ∈ A, score p x ≤ score p y := by
  simpa only [unit_eq] using ab (unit p) x hx

theorem covers_face {A B : Cloud n} (ab : covers A B) (ba : covers B A)
    (p : Dir n) : covers (face p A) (face p B) := by
  intro w x hx
  obtain ⟨hb,hm⟩ := (face_mem ..).mp hx
  obtain ⟨a,ha,_⟩ := ab w x hb
  obtain ⟨z,_,hz⟩ := exists_max_image A
    (fun y => (objective w y - objective w x)/(score p x - score p y)) ⟨a,ha⟩
  let t := (objective w z - objective w x)/(score p x - score p z) + 1
  obtain ⟨y,hy,hw⟩ := ab (fun i => t * unit p i + w i) x hb
  rw [perturb,perturb] at hw
  have hall (u : Vec n) (hu : u ∈ A) : score p u ≤ score p x := by
    obtain ⟨v,hv,hh⟩ := covers_score ba p u hu
    exact hh.trans (hm v hv)
  have he : score p x ≤ score p y := by
    by_contra! h
    have hc : (objective w y - objective w x)/(score p x - score p y) < t :=
      lt_of_le_of_lt (hz y hy) (lt_add_one _)
    have h' := (div_lt_iff₀ (sub_pos.mpr h)).mp hc
    linarith
  refine ⟨y, (face_mem ..).mpr ⟨hy,fun z' hz' => (hall z' hz').trans he⟩, ?_⟩
  rw [le_antisymm he (hall y hy)] at hw
  exact le_of_add_le_add_left hw

theorem covers_expose {A B : Cloud n} (ab : covers A B) (ba : covers B A)
    (ps : List (Dir n)) :
    covers (expose A ps) (expose B ps) ∧ covers (expose B ps) (expose A ps) := by
  induction ps with
  | nil => exact ⟨ab,ba⟩
  | cons p ps ih => exact ⟨covers_face ih.1 ih.2 p, covers_face ih.2 ih.1 p⟩

theorem covers_nontriv {A B : Cloud n} (ab : covers A B) (hb : 1 < B.card) :
    1 < A.card := by
  by_contra! h
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hb
  apply ne
  funext i
  have allpairs (u v : Vec n) (hu : u ∈ B) (hv : v ∈ B) : u i ≤ v i := by
    obtain ⟨a,ha,h1⟩ := covers_score ab (i,true) u hu
    obtain ⟨b,hb,h2⟩ := covers_score ab (i,false) v hv
    have e := card_le_one.mp h a ha b hb
    subst b
    simp [score] at h1 h2
    exact h1.trans h2
  exact le_antisymm (allpairs x y hx hy) (allpairs y x hy hx)

theorem survives_addend {F Q : Cloud n} {T : Shape n}
    (ab : covers (points T) (pair F Q)) (ba : covers (pair F Q) (points T))
    (nonempty : Q.Nonempty) (ps : List (Dir n)) (h : 1 < (expose F ps).card) :
    live T ps = 1 := by
  have hn : (expose Q ps).Nonempty := by
    clear h
    induction ps with
    | nil => exact nonempty
    | cons p ps ih =>
      obtain ⟨z,hz,hm⟩ := exists_max_image (expose Q ps) (score p) ih
      exact ⟨z,(face_mem ..).mpr ⟨hz,hm⟩⟩
  unfold live alive
  apply if_pos
  apply covers_nontriv (covers_expose ab ba ps).1
  rw [expose_pair]
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
  exact one_lt_card.mpr ⟨x+z, (pair_mem ..).mpr ⟨x,hx,z,hz,rfl⟩,
    y+z, (pair_mem ..).mpr ⟨y,hy,z,hz,rfl⟩,by simpa⟩


/-- Binary depth obstruction using only support-function equality.
No bound on the magnitude, degree or denominators of the leaves.
The expression may be the full unfolding of a circuit of equal depth. -/
theorem depth_inequality {F Q : Cloud n} {T : Shape n} {d t : ℕ}
    (hd : d ≤ n) (s : separated d (points T)) (hf : binary F)
    (hq : Q.Nonempty) (ab : covers (points T) (pair F Q))
    (ba : covers (pair F Q) (points T)) (many : 2^t < F.card) :
    (2*n)^t ≤ 4^(depth T) * (2*n-d)^t := by
  let inv : List (Dir n) → ℕ → Prop := fun ps k =>
    F.card ≤ 2^k * (expose F ps).card
  have root : inv [] 0 := by simp [inv,expose]
  have step (ps : List (Dir n)) (k : ℕ) (h : inv ps k) (i : Fin n) :
      inv ((i,vote F ps i)::ps) (k+1) := by
    unfold inv
    rw [pow_succ,mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (vote_step hf ps i))
  have lower : n^t*1 ≤ total (vote F) (live T) t := by
    apply total_lower _ root step
    intro ps h
    apply le_of_eq
    symm
    apply survives_addend ab ba hq
    by_contra! hsmall
    exact (not_lt.mpr (le_trans h ((Nat.mul_le_mul_left _ hsmall).trans
      (le_of_eq (mul_one _))))) many
  rw [mul_pow]
  rw [mul_one] at lower
  exact (Nat.mul_le_mul_left _ lower).trans (survival_bound hd s t (vote F))

#print axioms survival_bound
#print axioms depth_inequality

end
end FaceDepth
