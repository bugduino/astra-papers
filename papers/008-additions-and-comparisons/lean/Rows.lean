import Faces
namespace Astra
noncomputable section
open Classical Finset Submodule Module
variable {I : Type} [Fintype I]

/-- Every space of unreported moves inside a short sparse row span
has small dimension. D is the set of linear report directions. -/
def Obstruction (D : Set (V I)) (g ell R : ℕ) : Prop :=
  ∀ rows : List (V I), rows.length ≤ 2*g →
    (∀ i, rows.countP (fun w => decide (w i ≠ 0)) ≤ 2*ell) →
    ∀ U : Space I, U ≤ span ℝ {w | w ∈ rows} →
      (∀ w ∈ U, ∀ d ∈ D, form w d = 0) → finrank ℝ U < R

def Detects (J : Finset I) (U : Space I) : Prop :=
  ∀ x ∈ U, (∀ i ∈ J, x i = 0) → x = 0

lemma detecting (U : Space I) :
    ∃ J : Finset I, J.card ≤ finrank ℝ U ∧ Detects J U := by
  suffices ∀ n : ℕ, ∀ W : Space I, finrank ℝ W ≤ n →
      ∃ J : Finset I, J.card ≤ n ∧ Detects J W from this _ U le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hn
    by_cases h : ∀ x ∈ W, x = 0
    · exact ⟨∅,by simp,fun x hx _ => h x hx⟩
    push_neg at h
    obtain ⟨v,hv,hv'⟩ := h
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv' (funext h)
    obtain ⟨i,hi⟩ := hex
    let H : Space I := W ⊓ LinearMap.ker (LinearMap.proj i)
    have hlt : H < W := by
      refine lt_of_le_of_ne (show H ≤ W from inf_le_left) (fun hh => hi ?_)
      have hmem : v ∈ H := hh.symm ▸ hv
      exact hmem.2
    have hr := lt_of_lt_of_le (finrank_lt_finrank_of_lt hlt) hn
    obtain ⟨J,hJ,hdet⟩ := ih _ hr H le_rfl
    refine ⟨insert i J,(card_insert_le _ _).trans (by omega),?_⟩
    intro x hx hz
    exact hdet x ⟨hx,hz i (mem_insert_self _ _)⟩ fun j hj => hz _ (mem_insert_of_mem hj)

def sample (s : V I) (u : Fn I) : V I := fun i => s i * u (axis i (s i))
def rowsAt (s : V I) : List (Fn I) → List (V I)
  | [] => []
  | u::l => sample s u :: sample s (rect u) :: rowsAt s l

lemma rows_len (s : V I) (l : List (Fn I)) : (rowsAt s l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [rowsAt,ih]; omega

lemma rows_sparse (s : V I) (l : List (Fn I)) (i : I) :
    (rowsAt s l).countP (fun w => decide (w i ≠ 0)) ≤ 2*hits l (axis i (s i)) := by
  induction l with
  | nil => simp [rowsAt,hits]
  | cons u l ih =>
    by_cases hz : u (axis i (s i)) = 0
    · simp [rowsAt,List.countP_cons,sample,rect,hz] at ih ⊢
      exact ih
    · simp only [rowsAt,List.countP_cons,hits_cons,if_pos hz]
      split_ifs <;> omega

variable {D : Set (V I)} {S T : Reg I} {s : V I} {G : Space I} {l : List (Fn I)}
def restricted (D : Set (V I)) (G : Space I) : Space I where
  carrier := {w | w ∈ G ∧ ∀ d ∈ D, form w d = 0}
  zero_mem' := ⟨G.zero_mem,by simp [form]⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨G.add_mem ha hb,fun d hd => ?_⟩
    simp [form,add_mul,sum_add_distrib] at *
    rw [ha' d hd,hb' d hd,add_zero]
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    refine ⟨G.smul_mem c ha,fun d hd => ?_⟩
    change ∑ i, (c*a i)*d i = 0
    simp_rw [mul_assoc]
    rw [← mul_sum,show ∑ i, a i * d i = 0 from ha' d hd,mul_zero]

def Clean (s : V I) (D : Set (V I)) (G : Space I) (S : Reg I) : Prop :=
  ∀ h ∈ S, sample s h ∈ G ∧ ∀ d ∈ D, h d = 0

lemma Clean.store {u : Fn I} (h : Clean s D G S) (hu : sample s (rect u) ∈ G)
    (hz : ∀ d ∈ D, u d = 0) : Clean s D G (store S u) := by
  intro f hf
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hf
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨hx',hz'⟩ := h _ hx
  constructor
  · have eq : sample s (x + c • rect u) = sample s x + c • sample s (rect u) := by
      ext i
      simp only [sample,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact G.add_mem hx' (G.smul_mem _ hu)
  · intro d hd
    simp [hz' d hd,rect,hz d hd]

lemma Run.narrow (h : Run ⊤ S l T) (sign : ∀ i, s i = 1 ∨ s i = -1)
    (hc : Clean s D G S) (inc : ∀ w ∈ rowsAt s l, w ∈ G)
    (flat : ∀ u ∈ l, ∀ d ∈ D, u d = 0) : Run (restricted D G) S l T := by
  induction h with
  | nil => exact .nil _
  | @step S u l T hu _ ih =>
    have hz := flat u (by simp)
    obtain ⟨w,_,v,hv,heq⟩ := hu
    have ha : w = sample s u - sample s v := by
      ext i
      rw [heq]
      simp only [Pi.sub_apply,sample,Pi.add_apply,axis_apply]
      rcases sign i with hs|hs <;> rw [hs] <;> ring
    have hw : w ∈ restricted D G := by
      constructor
      · rw [ha]
        exact G.sub_mem (inc _ (by simp [rowsAt])) (hc v hv).1
      · intro d hd
        have h0 := hz d hd
        rw [heq,Pi.add_apply,(hc v hv).2 d hd,add_zero] at h0
        exact h0
    exact .step ⟨w,hw,v,hv,heq⟩ (ih (hc.store (inc _ (by simp [rowsAt])) hz)
      (fun r hr => inc r (by simp [rowsAt,hr])) (fun r hr => flat r (by simp [hr])))

lemma low_rank {g ell R : ℕ} (h : Run ⊤ ⊥ l T) (ho : Obstruction D g ell R)
    (hl : l.length ≤ g) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hh : ∀ i, hits l (axis i (s i)) < ell)
    (hz : ∀ u ∈ l, ∀ d ∈ D, u d = 0) :
    ∃ U J, Run U ⊥ l T ∧ Detects J U ∧ J.card < R := by
  let G : Space I := span ℝ {w | w ∈ rowsAt s l}
  let U := restricted D G
  have hr : finrank ℝ U < R := ho (rowsAt s l) (by rw [rows_len]; omega)
    (fun i => (rows_sparse s l i).trans (by have := hh i; omega))
    U (fun _ hw => hw.1) (fun _ hw => hw.2)
  obtain ⟨J,hJ,hd⟩ := detecting U
  have h0 : Clean s D G ⊥ := by
    intro f hf
    rw [mem_bot] at hf
    subst f
    have he : sample s 0 = 0 := by ext; simp [sample]
    exact ⟨he.symm ▸ G.zero_mem,by simp⟩
  exact ⟨U,J,h.narrow hs h0 (fun _ hw => subset_span hw) hz, hd,hJ.trans_lt hr⟩

end
end Astra
