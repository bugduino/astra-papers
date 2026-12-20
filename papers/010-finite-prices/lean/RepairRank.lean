import Reserve
namespace Astra.Finite
noncomputable section
open Classical Finset Submodule Module
variable {I Q : Type} [Fintype I] [Fintype Q] {z a b h g ell R c : ℕ}
    {G : Groups I Q} {E : Finset I} {i : I} {B : Raw I z} {W : Space I}

theorem restore (p : Peel G a b h) (hb : a < 2*b)
    (ker : ∀ x ∈ W, solves G x) (small : E.card ≤ h)
    (fit : Fits W B E) (zero : ∀ i ∈ E, ∀ j, B j i = 0) :
    ∃ C : Raw I z, W ≤ span ℝ (Set.range C) ∧
      (2*b-a)*density C ≤ (2*b-a)*density B + reserve G B E := by
  induction E using Finset.strongInductionOn generalizing B with
  | _ E ih =>
    by_cases ne : E.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne] at fit
      refine ⟨B,fun x hx => ?_,Nat.le_add_right _ _⟩
      obtain ⟨d,hd⟩ := fit x hx
      refine (mem_span_range_iff_exists_fun ℝ).mpr ⟨d,?_⟩
      funext i
      simpa [sum_apply] using hd i (by simp)
    obtain ⟨i,hi,many⟩ := p.next E ne small
    change b ≤ (onlyAt G E i).card at many
    obtain ⟨q,hq,least⟩ := exists_min_image (onlyAt G E i) (fun t => charge B (G t))
      (card_pos.mp (lt_of_lt_of_le (by omega) many))
    have step := reserve_step p hb many least
    have mem : G q ∩ E = {i} := (mem_filter.mp hq).2
    have good := fill_fits (zero i hi) fit ker hi mem
    have zs (j) (hj : j ∈ E.erase i) (t) : fill B i (G q) t j = 0 := by
      rw [fill,if_neg (mem_erase.mp hj).1]
      exact zero j (mem_erase.mp hj).2 _
    obtain ⟨C,hC,dc⟩ := ih _ (erase_ssubset hi) (le_trans card_erase_le small) good zs
    exact ⟨C,hC,dc.trans step⟩

theorem repair (p : Peel G a b h) (hb : a < 2*b) (cost : 2*b ≤ (2*b-a)*c)
    (ker : ∀ x ∈ W, solves G x) (rows : List (V I)) (len : rows.length ≤ z)
    (exc : (univ.filter fun i => 2*ell < rows.countP (fun w => decide (w i ≠ 0))).card ≤ h)
    (sub : W ≤ span ℝ {v | v ∈ rows}) :
    ∃ C : Raw I z, W ≤ span ℝ (Set.range C) ∧ density C ≤ c*(Fintype.card I*(2*ell)) := by
  obtain ⟨B,hB,hc⟩ := pad_rows rows len
  let E := univ.filter fun i => 2*ell < rows.countP (fun w => decide (w i ≠ 0))
  let D : Raw I z := fun j i => if i ∈ E then 0 else B j i
  have fit : Fits W D E := by
    intro x hx
    have xB : x ∈ span ℝ (Set.range B) :=
      span_mono (show {v | v ∈ rows} ⊆ Set.range B from fun v h => hB v h) (sub hx)
    obtain ⟨u,hu⟩ := (mem_span_range_iff_exists_fun ℝ).mp xB
    exact ⟨u,fun i hi => by simpa [D,hi,sum_apply] using congrFun hu i⟩
  have bd : density D ≤ Fintype.card I * (2*ell) := by
    have each (i) : width D i ≤ 2*ell := by
      by_cases hi : i ∈ E
      · simp [width,D,hi]
      · have : width D i = width B i := by simp [width,D,hi]
        rw [this,width,hc]
        exact le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
    simpa [density,width] using sum_le_sum (s:=univ) (fun i _ => each i)
  obtain ⟨C,hC,dc⟩ := restore (E:=E) p hb ker exc fit (fun i hi _ => by simp [D,hi])
  refine ⟨C,hC,le_of_mul_le_mul_left ?_ (show 0 < 2*b-a by omega)⟩
  calc
    _ ≤ (2*b-a)*density D + reserve G D E := dc
    _ ≤ (2*b-a)*density D + a*density D := Nat.add_le_add_left (p.cap D E) _
    _ = 2*b*density D := by rw [← add_mul,Nat.sub_add_cancel hb.le]
    _ ≤ _ := by rw [← mul_assoc (2*b-a)]; exact Nat.mul_le_mul cost bd

theorem robust_of_limit (p : Peel G a b h) (hb : a < 2*b) (cost : 2*b ≤ (2*b-a)*c)
    (ker : ∀ x ∈ W, solves G x) {D : Set (V I)}
    (lim : Limit D (2*g) (c*(Fintype.card I*(2*ell))) R)
    (chk : ∀ x ∈ W, ∀ u ∈ D, form x u = 0) : Robust W g ell R h := by
  intro rows len exc
  let U : Space I := W ⊓ span ℝ {v | v ∈ rows}
  obtain ⟨C,hC,h⟩ := repair p hb cost (W:=U) (fun x hx => ker x hx.1) rows len exc inf_le_right
  exact lim C h U hC fun x hx => chk x hx.1

#print axioms robust_of_limit
end
end Astra.Finite
