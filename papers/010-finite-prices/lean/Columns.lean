import Choices
namespace Astra.Finite
noncomputable section
open Classical Finset Submodule Module
variable {I X : Type}

/-- At most e omitted columns. The span may use arbitrary values on them. -/
def Robust [Fintype I] (K : Space I) (g ell R e : ℕ) :=
  ∀ rows : List (V I), rows.length ≤ 2*g →
    (univ.filter fun i => 2*ell < rows.countP (fun w => decide (w i ≠ 0))).card ≤ e →
    finrank ℝ (K ⊓ span ℝ {v | v ∈ rows} : Space I) < R

def flatAt (i : I) : Space I := LinearMap.ker (LinearMap.proj i)
def diag (q : I → X) (f : X → V I) : V I := fun i => f (q i) i

def picked (S : Set X) (q : I → X) : Tape I X → List (V I)
  | [] => []
  | g :: l => if Live S g then diag q g.u :: diag q g.z :: picked S q l else picked S q l

variable {S T : Set X} {q : I → X} {K W : Space I} {l b t : Tape I X}
    {g : Gate I X} {f : X → V I}

lemma picked_length (S : Set X) (q : I → X) (l : Tape I X) :
    (picked S q l).length = 2*count S l := by
  induction l with
  | nil => simp [picked]
  | cons g l ih =>
    by_cases h : Live S g <;> simp [picked,h,ih] <;> omega

lemma entries (h : Live S g) (hg : g ∈ l) (q : I → X) :
    diag q g.u ∈ picked S q l ∧ diag q g.z ∈ picked S q l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    rcases List.mem_cons.mp hg with rfl|hg'
    · simp [picked,h]
    · obtain ⟨u,z⟩ := ih hg'
      by_cases ha : Live S a <;> simp [picked,ha,u,z]

/-- Each column may come from a different continuation. -/
lemma columns {i : I} (ht : T ⊆ S) (hx : q i ∈ T)
    (ord : Ordered l) (hs : Safe T (flatAt i) l) :
    (picked S q l).countP (fun v => decide (v i ≠ 0)) + 2 * count T l ≤ 2 * count S l := by
  suffices ∀ b : Tape I X, (∀ a ∈ b, a ∈ l) →
      (picked S q b).countP (fun v => decide (v i ≠ 0)) + 2*count T b ≤ 2*count S b from
    this l (by simp)
  have st : ∀ a ∈ l, Stable T (flatAt i) a.u := by
    intro a ha
    obtain ⟨b,t,eq⟩ := List.append_of_mem ha
    rw [eq,List.append_cons] at ord hs
    exact ord.cut.final.2.stable hs.part.part
  intro b
  induction b with
  | nil => simp [picked]
  | cons a b ih =>
    intro h
    specialize ih fun g hg => h _ (List.mem_cons_of_mem _ hg)
    have ha := h a (by simp)
    by_cases hT : Live T a
    · obtain ⟨u,z⟩ := hT.members (st _ ha) (hs _ ha) _ hx
      have u' : diag q a.u i = 0 := u
      have z' : diag q a.z i = 0 := z
      simp only [picked,if_pos (hT.mono ht),count_cons,if_pos hT,List.countP_cons]
      simp [u',z'] at ih ⊢
      omega
    · by_cases hS : Live S a
      · simp only [picked,if_pos hS,count_cons,if_neg hT,List.countP_cons]
        split_ifs <;> omega
      · simp only [picked,if_neg hS,if_neg hT,count_cons,add_zero]; exact ih

lemma Wire.diagonal (h : Wire b f)
    (hz : ∀ a ∈ b, ∀ x ∈ S, a.z x - diag q a.z ∈ W)
    (x : X) (hx : x ∈ S) : f x - diag q f ∈ W := by
  induction h with
  | fixed v => change v - v ∈ W; simp
  | read hg => exact hz _ hg _ hx
  | @add a b _ _ ha hb =>
    change a x+b x-(diag q a+diag q b) ∈ W
    rw [add_sub_add_comm]
    exact W.add_mem ha hb
  | @sub a b _ _ ha hb =>
    change a x-b x-(diag q a-diag q b) ∈ W
    rw [sub_sub_sub_comm]
    exact W.sub_mem ha hb
  | @scale a c _ ha =>
    change c • a x-c • diag q a ∈ W
    rw [← smul_sub]
    exact W.smul_mem c ha

lemma charges (ord : Ordered b) (hq : ∀ i, q i ∈ S)
    (mem : ∀ a ∈ b, Live S a → diag q a.u ∈ W ∧ diag q a.z ∈ W) :
    ∀ a ∈ b, ∀ x ∈ S, a.z x - diag q a.z ∈ W := by
  induction ord with
  | nil => simp
  | @next l a _ hf ih =>
    specialize ih fun v hv => mem _ (List.mem_append_left _ hv)
    intro v hv x hx
    rcases List.mem_append.mp hv with h|h
    · exact ih _ h _ hx
    obtain rfl := List.mem_singleton.mp h
    have hu := hf.diagonal ih x hx
    by_cases live : Live S v
    · obtain ⟨u,z⟩ := mem v (by simp) live
      apply W.sub_mem _ z
      rcases v.branch x with e|e
      · rw [e]; exact W.zero_mem
      · rw [e]; simpa using W.add_mem hu u
    · rcases inactive live with he|he
      · have d : diag q v.z = 0 := funext fun i => by simp [diag,he _ (hq i)]
        simp [d,he x hx]
      · have d : diag q v.z = diag q v.u := funext fun i => by simp [diag,he _ (hq i)]
        rw [d,he x hx]
        exact hu

theorem row_space (ord : Ordered l) (hs : Safe S K l) (hq : ∀ i, q i ∈ S) :
    Safe S (K ⊓ span ℝ {v | v ∈ picked S q l}) l := by
  have hc := charges (W:=span ℝ {v | v ∈ picked S q l}) ord hq fun a ha h =>
    ⟨subset_span (entries h ha q).1,subset_span (entries h ha q).2⟩
  intro a ha x hx y hy
  exact ⟨hs _ ha _ hx _ hy,by simpa using
    (span ℝ {v | v ∈ picked S q l}).sub_mem (hc _ ha _ hx) (hc _ ha _ hy)⟩

end
end Astra.Finite
