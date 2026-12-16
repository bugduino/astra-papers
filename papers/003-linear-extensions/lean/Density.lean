import Orbits

/-!
Quantitative positivity via a neighborhood on the unit cube. Near every
point with coordinates in eighths there are s^|U| injective labelings
on grids of width 8 t s, for a fixed sufficiently large t. The
construction separates coordinates even if the sample values coincide.
-/
namespace Study003.Graph
noncomputable section
open Classical Finset Study003.Orders
variable {U : Type} [Fintype U] {s t : ℕ}

def template (c : U → Fin 8) (u : U) : ℝ := ((c u).val : ℝ) / 8

def offset (i : U → Fin s) (u : U) :=
  s * ((Fintype.equivFin U u).val + 1) + (i u).val

theorem offset_pos (hs : 0 < s) (i : U → Fin s) (u : U) : 0 < offset i u :=
  lt_of_lt_of_le (Nat.mul_pos hs (Nat.succ_pos _)) (Nat.le_add_right _ _)

theorem offset_lt (i : U → Fin s) (u : U) :
    offset i u < (Fintype.card U+1)*s := by
  have hh := Nat.mul_le_mul_left s (show (Fintype.equivFin U u).val+1 ≤ Fintype.card U from
    (Fintype.equivFin U u).isLt)
  unfold offset
  rw [mul_comm (Fintype.card U+1),Nat.mul_succ]
  exact Nat.add_lt_add_of_le_of_lt hh (i u).isLt

def placed (c : U → Fin 8) (t : ℕ) (i : U → Fin s) (u : U) :=
  (t*s)*(c u).val + offset i u

theorem placed_lt (c : U → Fin 8) (ht : Fintype.card U+1 ≤ t) (i : U → Fin s) (u : U) :
    placed c t i u < 8*t*s := by
  have h := (offset_lt i u).trans_le (Nat.mul_le_mul_right _ ht)
  unfold placed
  calc
    _ < (t*s)*((c u).val+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left h _
    _ ≤ t*s*8 := Nat.mul_le_mul_left _ (c u).isLt
    _ = _ := by ring

theorem recover_address (c : U → Fin 8) (ht : Fintype.card U+1 ≤ t)
    (hs : 0 < s) (i j : U → Fin s) (u v : U)
    (e : placed c t i u = placed c t j v) : u = v ∧ i u = j v := by
  have o (a : U → Fin s) (x : U) : offset a x < t*s :=
    (offset_lt a x).trans_le (Nat.mul_le_mul_right _ ht)
  have he := congrArg (· % (t*s)) e
  simp only [placed,Nat.mul_add_mod,Nat.mod_eq_of_lt (o i u),Nat.mod_eq_of_lt (o j v)] at he
  constructor
  · have h := congrArg (· / s) he
    simp only [offset,Nat.mul_add_div hs,Nat.div_eq_of_lt (i u).isLt,
      Nat.div_eq_of_lt (j v).isLt,add_zero] at h
    exact (Fintype.equivFin U).injective (Fin.ext (Nat.succ.inj h))
  · have h := congrArg (· % s) he
    simp only [offset,Nat.mul_add_mod,Nat.mod_eq_of_lt (i u).isLt,
      Nat.mod_eq_of_lt (j v).isLt] at h
    exact Fin.ext h

def place (c : U → Fin 8) (ht : Fintype.card U+1 ≤ t)
    (hs : 0 < s) (i : U → Fin s) : Label U (8*t*s) :=
  ⟨fun u => ⟨placed c t i u,placed_lt c ht i u⟩,
    fun u v h => (recover_address c ht hs i i u v (congrArg Fin.val h)).1⟩

theorem place_inj (c : U → Fin 8) (ht : Fintype.card U+1 ≤ t) (hs : 0 < s) :
    Function.Injective (place c ht hs) := by
  intro i j h
  funext u
  exact (recover_address c ht hs i j u u (congrArg (fun y => (y.val u).val) h)).2

theorem place_mem (c : U → Fin 8) (ht : Fintype.card U+1 ≤ t) (hs : 0 < s)
    (i : U → Fin s) : place c ht hs i ∈ Orders.interior U (8*t*s) :=
  mem_filter.mpr ⟨mem_univ _,fun u => (offset_pos hs i u).trans_le (Nat.le_add_left _ _)⟩

theorem place_near (c : U → Fin 8) (ht : Fintype.card U+1 ≤ t) (hs : 0 < s)
    (i : U → Fin s) {δ : ℝ} (hd : 0 < δ)
    (large : ((Fintype.card U : ℝ)+1) < δ * (8*t)) :
    dist (coord (place c ht hs i)) (template c) < δ := by
  apply (dist_pi_lt_iff hd).mpr
  intro u
  rw [Real.dist_eq]
  change |((placed c t i u : ℕ) : ℝ) / ↑(8*t*s : ℕ) - ((c u).val : ℝ)/8| < δ
  have ht' : 0 < t := by omega
  have den : (0 : ℝ) < ↑(8*t*s : ℕ) := by positivity
  have pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have out := mul_lt_mul_of_pos_right large pos
  have hi : (offset i u : ℝ) < (↑(Fintype.card U) + 1) * s := by
    exact_mod_cast offset_lt i u
  have lo : (0 : ℝ) < offset i u := Nat.cast_pos.mpr (offset_pos hs i u)
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ den,div_lt_iff₀ den]
  unfold placed
  push_cast
  constructor <;> linarith

theorem many (c : U → Fin 8) (f : (U → ℝ) → ℝ)
    (hc : ContinuousAt f (template c)) (hp : 0 < f (template c)) (D : ℕ) :
    ∃ (a : ℝ) (t : ℕ), 0 < a ∧ D ≤ t ∧ 0 < t ∧
    ∀ s : ℕ, 0 < s → ∃ Y : Finset (Label U (8*t*s)),
      Y ⊆ Orders.interior U (8*t*s) ∧ Y.card = s^Fintype.card U ∧
      ∀ y ∈ Y, a ≤ f (coord y) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hp)
  obtain ⟨r,hr⟩ := exists_nat_gt (((Fintype.card U : ℝ)+1)/δ)
  let t := r + Fintype.card U + 1 + D
  have ht : Fintype.card U+1 ≤ t := by omega
  have large : (Fintype.card U : ℝ)+1 < δ * (8*t) := by
    rw [div_lt_iff₀ hd] at hr
    have le : (r : ℝ) ≤ 8*(t:ℝ) := by exact_mod_cast (show r ≤ 8*t by omega)
    rw [mul_comm δ]
    exact hr.trans_le (mul_le_mul_of_nonneg_right le hd.le)
  refine ⟨_,t,half_pos hp,by omega,by omega,?_⟩
  intro s hs
  refine ⟨univ.image (place c ht hs),?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact place_mem c ht hs i
  · rw [card_image_of_injective _ (place_inj c ht hs),card_univ,
      Fintype.card_fun,Fintype.card_fin]
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have e := hδ (place_near c ht hs i hd large)
    rw [Real.dist_eq,abs_lt] at e
    linarith [e.1]

#print axioms many

theorem scale_general {D t s : ℕ} (d : 0 < D) (td : D ≤ t)
    (hs : D^2 * (8*t)^(D-1) < s) :
    let m := 8*t*s
    D^2 * m^(D-1) < m.choose D := by
  dsimp only
  have pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  have small : D^2 * (8*t*s)^(D-1) < s^D := by
    rw [mul_pow,← mul_assoc]
    have h := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (n := D-1) pos)
    rw [← pow_succ',Nat.sub_add_cancel d] at h
    exact h
  have big := (grid_scale D s d (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ td) _)) hs)).2
  exact small.trans_le (big.trans (Nat.choose_le_choose D
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ td))))

private theorem sum_bound {m : ℕ} {a : ℝ} {Y : Finset (Label U m)}
    {f : (U → ℝ) → ℝ} (sub : Y ⊆ Orders.interior U m)
    (count : Y.card = s^Fintype.card U) (low : ∀ y ∈ Y, a ≤ f (coord y))
    (ok : ∀ y ∈ Orders.interior U m, 0 ≤ f (coord y)) :
    (s : ℝ)^Fintype.card U * a ≤ ∑ y ∈ Orders.interior U m, f (coord y) := by
  calc
    _ = ∑ _y ∈ Y, a := by rw [sum_const,nsmul_eq_mul,count,Nat.cast_pow]
    _ ≤ ∑ y ∈ Y, f (coord y) := sum_le_sum low
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun y hy _ => ok y hy)

/-- The factor on the grid sum contains one m per lower element.
The exponent D also accounts for all upper choices. -/
theorem strict_sum (c : U → Fin 8) (f : (U → ℝ) → ℝ)
    (hc : ContinuousAt f (template c)) (hp : 0 < f (template c))
    (ok : ∀ m, 0 < m → ∀ y ∈ Orders.interior U m, 0 ≤ f (coord y))
    (D d : ℕ) (hd : 0 < D) (dim : D = d + Fintype.card U) :
    ∃ m : ℕ, 0 < m ∧ D^2 * m^(D-1) < m.choose D ∧
      ((D^2 * m^(D-1) : ℕ) : ℝ) <
        (m : ℝ)^d * ∑ y ∈ Orders.interior U m, f (coord y) := by
  obtain ⟨a,t,ha,td,ht,box⟩ := many c f hc hp D
  let B := D^2 * (8*t)^(D-1)
  obtain ⟨r,hr⟩ := exists_nat_gt ((B:ℝ)/a)
  let s := B + r + 1
  let m := 8*t*s
  have hs : B < s := by omega
  have sp : 0 < s := by omega
  have mp : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) ht) sp
  refine ⟨m,mp,scale_general hd td hs,?_⟩
  have hB : (B : ℝ) < s*a := by
    rw [div_lt_iff₀ ha] at hr
    exact hr.trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show r ≤ s by omega)) ha.le)
  obtain ⟨Y,sub,count,low⟩ := box s sp
  have sumLe := sum_bound sub count low (ok m mp)
  have ss : (0 : ℝ) < s := Nat.cast_pos.mpr sp
  have mx : (s : ℝ) ≤ m :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) ht))
  have ee : D^2 * m^(D-1) = B*s^(D-1) := by
    unfold B m
    rw [mul_pow, mul_assoc]
  rw [ee,Nat.cast_mul,Nat.cast_pow]
  calc
    _ < ((s : ℝ)*a)*s^(D-1) := mul_lt_mul_of_pos_right hB (pow_pos ss _)
    _ = (s : ℝ)^D * a := by
      rw [mul_right_comm,← pow_succ',Nat.sub_add_cancel hd]
    _ = (s : ℝ)^d * (s^Fintype.card U * a) := by rw [dim,pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ ss.le mx _) sumLe
      (mul_nonneg (pow_nonneg ss.le _) ha.le) (pow_nonneg (ss.le.trans mx) _)

#print axioms strict_sum

end
end Study003.Graph
