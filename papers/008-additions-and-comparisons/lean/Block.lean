import Rows
namespace Astra
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {U : Space I}
  {l k : List (Fn I)} {E B : Finset (V I)} {f : Fn I} {d : V I}

/-- Only the linear parts of the initial block are restricted to U. -/
def Split (U : Space I) (l k : List (Fn I)) (f : Fn I) : Prop :=
  ∃ S T, Run U ⊥ l S ∧ Run ⊤ S k T ∧ Ready ⊤ T f

lemma Split.network (h : Split U l k f) : Network (l++k) f := by
  obtain ⟨_,_,hl,hk,hf⟩ := h
  exact ⟨_,hl.enlarge.join hk,hf⟩

lemma Split.restrict (h : Split U l k f) (hs : Supports E f) (hb : Face E B d) :
    ∃ l' k' a, Split U l' k' a ∧ Supports B a ∧
      l'.length + hits l d = l.length ∧ k'.length ≤ k.length := by
  obtain ⟨S,T,hl,hk,hf⟩ := h
  obtain ⟨l',S',hl',hp,hsize⟩ := hl.push (.empty _ d)
  obtain ⟨k',T',hk',ht,hklen⟩ := hk.push hp.weaken
  obtain ⟨a,ha,hr⟩ := ht.read hf
  exact ⟨l',k',a,⟨S',T',hl',hk',ha⟩,hr.face hs hb,hsize,by omega⟩

def Fixed (E : Finset (V I)) (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ y ∈ E, ∀ z ∈ E, y i = z i

lemma Split.fix (h : Split U l k f) (hs : Supports E f) (he : Binary E) (J : Finset I) :
    ∃ B l' k' a, B ⊆ E ∧ Fixed B J ∧ Split U l' k' a ∧ Supports B a ∧
      E.card ≤ 2^J.card * B.card ∧ k'.length ≤ k.length := by
  induction J using Finset.induction_on generalizing l k f E with
  | empty => exact ⟨E,l,k,f,Subset.rfl,by simp [Fixed],h,hs,by simp,le_rfl⟩
  | @insert i J hi ih =>
    obtain ⟨C,s,_,face,hsize,hfix⟩ := majority he hs.ne i
    obtain ⟨l₁,k₁,b,hb,hb',_,hlen⟩ := h.restrict hs face
    obtain ⟨B,l',k',a,hsub,hfix',ha,ha',hc,hk⟩ :=
      ih hb hb' (fun y hy => he y (face.sub hy))
    refine ⟨B,l',k',a,Subset.trans hsub face.sub,?_,ha,ha',?_,hk.trans hlen⟩
    · intro j hj y hy z hz
      rcases mem_insert.mp hj with rfl|hj
      · exact hfix _ (hsub hy) _ (hsub hz)
      · exact hfix' _ hj _ hy _ hz
    · rw [card_insert_of_not_mem hi,pow_succ',mul_assoc]
      exact hsize.trans (Nat.mul_le_mul_left _ hc)

lemma store_zero : store (⊥ : Reg I) 0 = ⊥ := by
  have he : rect (0 : Fn I) = 0 := by ext; simp [rect]
  simp [store,he]

/-- If the tested positions determine all linear rows in the block,
each remaining first gate either vanishes or is made strict by a
direction which preserves every remaining word. -/
lemma Split.clear (h : Split U l k f) (hs : Supports E f) {J : Finset I}
    (hj : Fixed E J) (hd : Detects J U) :
    ∃ k' a, Network k' a ∧ Supports E a ∧ k'.length ≤ k.length := by
  suffices ∀ n : ℕ, ∀ (l k : List (Fn I)) (f : Fn I), l.length = n →
      Split U l k f → Supports E f →
      ∃ k' a, Network k' a ∧ Supports E a ∧ k'.length ≤ k.length from
    this _ l k f rfl h hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l k f hlen hh hsup
    cases l with
    | nil => exact ⟨k,f,by simpa using hh.network,hsup,le_rfl⟩
    | cons u l =>
      have first : ∃ w ∈ U, u = form w := by
        obtain ⟨_,_,hr,_,_⟩ := hh
        cases hr with
        | step hu _ =>
          obtain ⟨w,hw,v,hv,heq⟩ := hu
          rw [mem_bot] at hv
          exact ⟨w,hw,by simpa [hv] using heq⟩
      obtain ⟨w,hw,hu⟩ := first
      by_cases hw0 : w = 0
      · have hz : u = 0 := by rw [hu,hw0]; ext; simp [form]
        rw [hz] at hh
        obtain ⟨S,T,hr,hk,hf⟩ := hh
        cases hr with
        | step _ ht =>
          rw [store_zero] at ht
          exact ih l.length (by simp at hlen; omega) l k f rfl ⟨S,T,ht,hk,hf⟩ hsup
      · have hex : ∃ i ∈ J, w i ≠ 0 := by
          by_contra hbad
          exact hw0 (hd w hw (fun i hi => by_contra fun he => hbad ⟨i,hi,he⟩))
        obtain ⟨i,hi,hw'⟩ := hex
        have hflat : Flat E (axis i 1) := by
          intro y hy z hz
          simp [hj i hi y hy z hz]
        obtain ⟨l',k',a,hh',hs',hl,hk⟩ := hh.restrict hsup (hflat.self hsup.ne)
        have hlt : l'.length < n := by
          rw [hits_cons,if_pos (show u (axis i 1) ≠ 0 by simp [hu,hw'])] at hl
          omega
        obtain ⟨k'',b,hb,hb',hlen'⟩ := ih _ hlt l' k' a rfl hh' hs'
        exact ⟨k'',b,hb,hb',hlen'.trans hk⟩

theorem clear_block (h : Split U l k f) (hs : Supports E f) (he : Binary E)
    {J : Finset I} (hd : Detects J U) :
    ∃ B k' a, B ⊆ E ∧ Network k' a ∧ Supports B a ∧
      E.card ≤ 2^J.card * B.card ∧ k'.length ≤ k.length := by
  obtain ⟨B,_,_,_,hsub,hfix,hb,hs',hc,hk⟩ := h.fix hs he J
  obtain ⟨k',a,ha,ha',hlen⟩ := hb.clear hs' hfix hd
  exact ⟨B,k',a,hsub,ha,ha',hc,hlen.trans hk⟩

end
end Astra
