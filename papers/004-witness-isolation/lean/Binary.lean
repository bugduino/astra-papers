import Chance

namespace Iso
open Finset
noncomputable section

abbrev V (I : Type) := I → Bool
variable {I J : Type}

def tri (x y z : V I) : V I := fun i => x i ^^ y i ^^ z i
def Flat (P : V I → Prop) : Prop :=
  ∀ ⦃x y z⦄, P x → P y → P z → P (tri x y z)

def Aff (f : V I → Bool) : Prop :=
  ∀ x y z, f (tri x y z) = (f x ^^ f y ^^ f z)

abbrev Row (I : Type) := {f : V I → Bool // Aff f}

theorem aff_const (b : Bool) : Aff (fun _ : V I => b) := by
  intro x y z
  simp

theorem aff_var (i : I) : Aff (fun x : V I => x i) := fun _ _ _ => rfl

theorem aff_xor {f g : V I → Bool} (hf : Aff f) (hg : Aff g) :
    Aff (fun x => f x ^^ g x) := by
  intro x y z
  dsimp only
  rw [hf x y z, hg x y z]
  exact (show ∀ a b c d e f : Bool, (a ^^ b ^^ c ^^ (d ^^ e ^^ f)) = (a ^^ d ^^ (b ^^ e) ^^ (c ^^ f)) by decide) _ _ _ _ _ _

instance rowInhabited (I : Type) : Inhabited (Row I) := ⟨⟨_, aff_const false⟩⟩

def rowLaw (I : Type) [Fintype I] : D (Row I) := by
  classical
  exact D.avg (Row I)

def flip (g : Row I) : Row I ≃ Row I where
  toFun f := ⟨_,aff_xor f.property g.property⟩
  invFun f := ⟨_,aff_xor f.property g.property⟩
  left_inv f := by
    apply Subtype.ext; funext x
    change (f.val x ^^ g.val x ^^ g.val x) = _
    simp [Bool.xor_assoc]
  right_inv f := by
    apply Subtype.ext; funext x
    change (f.val x ^^ g.val x ^^ g.val x) = _
    simp [Bool.xor_assoc]

theorem row_perm [Fintype I] (g : Row I) (f : Row I → ℝ) :
    (rowLaw I).E (fun a => f (flip g a)) = (rowLaw I).E f := by
  classical
  exact D.avg_perm (flip g) f

def hit (x : V I) (a : Row I) : ℝ := bit (a.val x = false)
theorem fair [Fintype I] (x : V I) : (rowLaw I).E (hit x) = 1/2 := by
  let g : Row I := ⟨_,aff_const true⟩
  have he (a : Row I) : hit x (flip g a) = 1 - hit x a := by
    change bit ((a.val x ^^ true) = false) = 1 - bit (a.val x = false)
    cases a.val x <;> simp
  have h := row_perm g (hit x)
  simp_rw [he, D.sub, D.const] at h
  linarith

theorem pair [Fintype I] {x y : V I} (h : x ≠ y) :
    (rowLaw I).E (fun a => hit x a * hit y a) = 1/4 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! hh
    exact h (funext hh)
  let g : Row I := ⟨_,aff_xor (aff_var i) (aff_const (x i))⟩
  have gx : g.val x = false := Bool.xor_self _
  have gy : g.val y = true := by
    change (y i ^^ x i) = true
    cases hx : x i <;> cases hy : y i <;> simp_all
  have he (a : Row I) : hit x (flip g a) * hit y (flip g a) =
      hit x a - hit x a * hit y a := by
    change bit ((a.val x ^^ g.val x) = false) * bit ((a.val y ^^ g.val y) = false) =
      bit (a.val x = false) - bit (a.val x = false) * bit (a.val y = false)
    rw [gx,gy]
    cases a.val x <;> cases a.val y <;> simp
  have hh := row_perm g (fun a => hit x a * hit y a)
  simp_rw [he,D.sub, fair] at hh
  linarith

def cut (s : Finset (V I)) (a : Row I) := s.filter (fun x => a.val x = false)

theorem cut_count (s : Finset (V I)) (a : Row I) :
    ((cut s a).card:ℝ) = ∑ x ∈ s, hit x a := by
  classical
  unfold cut
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by cases h : a.val x <;> simp [hit,h]

theorem cut_mean [Fintype I] (s : Finset (V I)) :
    (rowLaw I).E (fun a => ((cut s a).card:ℝ)) = s.card / 2 := by
  simp_rw [cut_count]
  rw [D.sum]
  simp [fair]
  ring

theorem cut_square [Fintype I] (s : Finset (V I)) :
    (rowLaw I).E (fun a => ((cut s a).card:ℝ)^2) =
      ((s.card:ℝ)^2 + s.card) / 4 := by
  classical
  have he (x y : V I) :
      (rowLaw I).E (fun a => hit x a * hit y a) = 1/4 + (if x = y then 1/4 else 0) := by
    by_cases h : x = y
    · subst y
      have hh (a : Row I) : hit x a * hit x a = hit x a := by
        unfold hit
        cases a.val x <;> simp
      simp_rw [hh, fair]
      norm_num
    · simp [pair h, h]
  simp_rw [cut_count, sq, sum_mul, mul_sum, D.sum, he]
  simp [sum_add_distrib, sum_ite_eq]
  ring

theorem cut_flat {s : Finset (V I)} (hs : Flat (· ∈ s)) (a : Row I) :
    Flat (· ∈ cut s a) := by
  intro x y z hx hy hz
  simp only [cut,mem_filter] at *
  exact ⟨hs hx.1 hy.1 hz.1,by rw [a.property, hx.2,hy.2,hz.2]; rfl⟩

theorem cut_sizes {s : Finset (V I)} (hs : Flat (· ∈ s)) (a : Row I) :
    (cut s a).card = 0 ∨ (cut s a).card = s.card ∨ 2*(cut s a).card = s.card := by
  classical
  let t := s.filter (fun x => a.val x ≠ false)
  have he : (cut s a).card + t.card = s.card := by
    have hv (x : V I) : (if a.val x = false then 1 else 0:ℕ) + (if a.val x ≠ false then 1 else 0) = 1 := by cases a.val x <;> simp
    have hb := sum_congr (s₁:=s) rfl (fun x _ => hv x)
    rw [sum_add_distrib, sum_boole, sum_boole] at hb
    simpa [cut,t] using hb
  by_cases h0 : (cut s a).card = 0
  · exact Or.inl h0
  by_cases h1 : t.card = 0
  · exact Or.inr (Or.inl (by omega))
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h1)
  simp only [cut,t,mem_filter] at hx hy
  have inv (z : V I) : tri x y (tri x y z) = z := by
    funext j
    unfold tri
    cases x j <;> cases y j <;> cases z j <;> rfl
  have hc : (cut s a).card = t.card := by
    apply card_nbij' (tri x y) (tri x y)
    · intro z hz
      simp only [cut,t,mem_filter] at *
      exact ⟨hs hx.1 hy.1 hz.1, by rw [a.property x y z,hx.2]; simp [hy.2,hz.2]⟩
    · intro z hz
      simp only [cut,t,mem_filter] at *
      exact ⟨hs hx.1 hy.1 hz.1, by rw [a.property x y z,hx.2]; simp [hy.2,hz.2]⟩
    · exact fun z _ => inv z
    · exact fun z _ => inv z
  omega
end
end Iso
