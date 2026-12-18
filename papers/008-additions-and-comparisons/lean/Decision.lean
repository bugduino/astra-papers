import Padding
namespace Astra.Study
noncomputable section
open Classical Finset CNF
variable {N n c : ℕ}

def words (N : ℕ) : Finset (V (Fin N)) :=
  if Scales.threshold ≤ N then Scales.family side N else
    (univ.filter (side N)).image word

theorem binary (N : ℕ) : Binary (words N) := by
  rw [words]
  split
  · exact Scales.binary _ _
  · intro y hy i
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    simp [word]

structure TailView (N : ℕ) where
  size : ℕ
  ix : Fin size → Fin N
  half : N ≤ 2*size
  upper : size ≤ N
  exactView : ∀ a : Bits size, side size a ↔ ∃ z ∈ words N, z ∘ ix = word a

def view (N : ℕ) : TailView N := by
  by_cases h : Scales.threshold ≤ N
  · let f := Scales.fits h
    let d := Scales.room h
    have hu := Scales.half h
    refine ⟨N-(Scales.layout h).length (Scales.chosen N),Layout.tailIx d,
      by omega,Nat.sub_le _ _,?_⟩
    intro a
    rw [words,if_pos h,Scales.family,dif_pos h]
    constructor
    · intro ha
      let x : (Scales.layout h).Pos → Bool := fun _ => false
      let H := ((Layout.packet f).get (fun _ => false)).1
      let b := (Layout.packet f).put (H,(Scales.layout h).report H x)
      obtain ⟨ht,hb,hs⟩ := Layout.parts d x b a
      refine ⟨word (Layout.place d x b a),(Layout.mem_language _ _ _ _).mpr
        ⟨_,?_,rfl⟩,congrArg word hs⟩
      change Layout.accepts f d (side _) (Layout.place d x b a)
      have he : (Layout.packet f).get b = (H,(Scales.layout h).report H x) :=
        (Layout.packet f).law _
      unfold Layout.accepts
      dsimp only
      rw [ht,hb,hs,he]
      exact ⟨rfl,ha⟩
    · rintro ⟨z,hz,hz'⟩
      obtain ⟨w,hw,rfl⟩ := (Layout.mem_language _ _ _ _).mp hz
      have he : w ∘ Layout.tailIx d = a := word_inj hz'
      rw [← he]
      exact hw.2
  · refine ⟨N,id,by omega,le_rfl,?_⟩
    intro a
    rw [words,if_neg h]
    constructor
    · exact fun ha => ⟨word a,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩,rfl⟩
    · rintro ⟨z,hz,hz'⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have hh : w = a := word_inj hz'
      exact hh ▸ (mem_filter.mp hw).2

def padding (n c : ℕ) := 10*(n+1024*(c+1)^2)+2

lemma size_bound (n c : ℕ) : n+1024*(c+1)^2 ≤ room (view (padding n c)).size := by
  have hh := (view (padding n c)).half
  unfold room
  unfold padding at *
  omega

lemma has_room (n c : ℕ) : 0 < (view (padding n c)).size := by
  have hh := (view (padding n c)).half
  unfold padding at *
  omega

def lockBits (F : Formula n c) : Fix (room (view (padding n c)).size) → Bool :=
  lock (encode F (by have := size_bound n c; omega) (enough (by have := size_bound n c; omega)))

def lockPos (n c : ℕ) : Fix (room (view (padding n c)).size) → Fin (padding n c) :=
  (view (padding n c)).ix ∘ pins (fits (has_room n c))

lemma lift_pin {B : Type} [Fintype B] {M : ℕ} (F : Finset (V (Fin N))) (hf : Binary F) (ix : Fin M → Fin N)
    (exactView : ∀ a : Bits M, side M a ↔ ∃ z ∈ F, z ∘ ix = word a)
    (p : B → Fin M) (b : B → Bool) :
    PinSat F (ix ∘ p) b ↔ ∃ z, side M z ∧ z ∘ p = b := by
  constructor
  · rintro ⟨z,hz,hpin⟩
    have hb := hf z hz
    let a : Bits M := fun i => decide (z (ix i) = 1)
    have ha : z ∘ ix = word a := by
      funext i
      rcases hb (ix i) with h|h <;> simp [word,a,h]
    refine ⟨a,(exactView a).mpr ⟨z,hz,ha⟩,?_⟩
    have ha' := congrArg (fun y => y ∘ p) ha
    apply word_inj
    exact ha'.symm.trans hpin
  · rintro ⟨a,ha,hpin⟩
    obtain ⟨z,hz,he⟩ := (exactView a).mp ha
    exact ⟨z,hz,(congrArg (fun y => y ∘ p) he).trans (congrArg word hpin)⟩

theorem reduction (F : Formula n c) :
    PinSat (words (padding n c)) (lockPos n c) (lockBits F) ↔ ∃ x, Satisfies F x := by
  have he := size_bound n c
  unfold lockPos lockBits
  exact (lift_pin _ (binary _) _ (view (padding n c)).exactView _ _).trans (side_reduction (has_room n c) F (by omega) (enough (by omega)))

variable {A : Set (Fn (Fin N))} {f a : Fn (Fin N)} {K : ℝ}

theorem addition_bound (h : Scales.threshold ≤ N) (hc : Positive (Fin N) n A)
    (hout : f ∈ A) (ha : Approximates (words N) K f) :
    N^4 ≤ (2^103 * n * (Nat.log 2 N)^3)^3 := by
  rw [words,if_pos h] at ha
  exact Scales.additions h side_ok hc hout ha

theorem signed_bound (h : Scales.threshold ≤ N) (hc : Signed (Fin N) n A)
    (hout : f ∈ A) (hs : Supports (words N) a) (err : ∀ x, |a x - f x| ≤ K) :
    N^4 ≤ (2^103 * n * (Nat.log 2 N)^3)^3 := by
  rw [words,if_pos h] at hs
  exact Scales.rectifiers h side_ok hc hout hs err

#print axioms addition_bound
#print axioms signed_bound
#print axioms reduction
end
end Astra.Study
