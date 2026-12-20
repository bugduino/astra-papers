import Copies
import Level

/-! A finite reduction on the original flagged language, using the
actual circuit shadow at one explicitly constructed price direction. -/
namespace Astra.Share
noncomputable section
open Classical Finset CNF
variable {L n c : ℕ}

def priority (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) :=
  extend (places hc) (favor (word (pattern F hn hc)))

def ideal (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) :=
  form (word (pattern F hn hc)) (favor (word (pattern F hn hc)))

lemma pri_hit (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    {y} (he : y ∘ places hc = word (pattern F hn hc)) :
    form y (priority F hn hc) = ideal F hn hc := by
  change (form y ∘ extend (places hc)) _ = _
  rw [form_extend,he]
  rfl

lemma pri_miss (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    {y} (hy : y ∈ flagged L) (miss : y ∘ places hc ≠ word (pattern F hn hc)) :
    form y (priority F hn hc) ≤ ideal F hn hc - 1 := by
  let a := word (pattern F hn hc)
  let b := y ∘ places hc
  have hb : Binary ({a,b} : Finset _) := by
    intro z hz i
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · simp [a,word]
    · exact binary_flagged L y hy _
  have g := gain hb (y:=a) (a:=b) (by simp) (by simp) miss
  change (form y ∘ extend (places hc)) _ ≤ _
  rw [form_extend]
  change form b (favor a) ≤ form a (favor a) - 1
  linarith

lemma variation {I : Type} [Fintype I] (w a b : V I)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    form a w - form b w ≤ ∑ i, |w i| := by
  rw [form,form,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rcases ha i with hx|hx <;> rcases hb i with hy|hy <;>
    simp [hx,hy,le_abs_self,neg_le_abs]

def probe (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (w : V (Fin n)) (t : ℝ) :=
  t • priority F hn hc + extend (active hn) w

def offset (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (t : ℝ) :=
  t * ideal F hn hc

lemma probe_score (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    (w : V (Fin n)) (t : ℝ) (y : V (Fin (5*L+1))) :
    form y (probe F hn hc w t) = t * form y (priority F hn hc)
      + form (y ∘ active hn) w := by
  rw [probe,form_add,form_smul]
  exact congrArg (_ + ·) (congrFun (form_extend (active hn) y) w)

/-- Every optimizing assignment gives a whole cube of co-winners. -/
theorem expose_at (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    {h} (hs : Supports (flagged L) h) (w : V (Fin n))
    (t : ℝ) (ht : (∑ i, |w i|) < t) (x : Bits n) (hx : Satisfies F x)
    (best : ∀ b, Satisfies F b → form (word b) w ≤ form (word x) w) :
    h (probe F hn hc w t) = offset F hn hc t + form (word x) w ∧
    Rich (flagged L) h (2^((L-need L c)+(4*L-n))) (probe F hn hc w t) := by
  let d := probe F hn hc w t
  let v := offset F hn hc t + form (word x) w
  have high : ∀ y ∈ flagged L, form y d ≤ v := by
    intro y hy
    dsimp only [d,v,offset]
    rw [probe_score]
    by_cases hit : y ∘ places hc = word (pattern F hn hc)
    · obtain ⟨b,hb,he⟩ := sound F hn hc hy hit
      rw [pri_hit F hn hc hit,he]
      exact add_le_add le_rfl (best b hb)
    · have h₁ := mul_le_mul_of_nonneg_left (pri_miss F hn hc hy hit)
        (show 0 ≤ t from (by positivity : 0 ≤ ∑ i, |w i|).trans ht.le)
      have h₂ := variation w (y ∘ active hn) (word x)
        (fun i => binary_flagged L y hy _) (fun i => by simp [word])
      linarith
  have att : ∀ y ∈ copies F hn hc x, form y d = v := by
    intro y hy
    obtain ⟨_,hk,hv⟩ := mem_filter.mp hy
    dsimp only [d,v,offset]
    rw [probe_score,pri_hit F hn hc hk,hv]
  have count := many F hn hc x hx
  obtain ⟨y,hy⟩ := card_pos.mp ((by positivity : 0 < 2^((L-need L c)+(4*L-n))).trans_le count)
  have he : h d = v := (top_at hs d (mem_filter.mp hy).1
    (fun z hz => (high z hz).trans_eq (att y hy).symm)).trans (att y hy)
  refine ⟨he,?_⟩
  have sub : copies F hn hc x ⊆ (flagged L).filter (fun a => form a d = h d) :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(att z hz).trans he.symm⟩
  unfold Rich
  exact_mod_cast count.trans (card_le_card sub)

def direction (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (w : V (Fin n)) :=
  (1 + ∑ i, |w i|) • priority F hn hc + extend (active hn) w

def baseline (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (w : V (Fin n)) :=
  (1 + ∑ i, |w i|) * ideal F hn hc

/-- Arbitrary real objectives on a smaller satisfiable formula can be read
from the shadow. The circuit itself is used only on the exact share level. -/
theorem optimize (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    {μ : ℝ} (pμ : 1 < μ) (room : μ ≤ 2^((L-need L c)+(4*L-n)))
    {h} (hs : Supports (flagged L) h) {A f a}
    (p : Program _ A) (ho : (f,a) ∈ A)
    (ok : Fits (flagged L) f (fun x => mass (flagged L) h x = μ))
    (w : V (Fin n)) (x : Bits n) (hx : Satisfies F x)
    (best : ∀ b, Satisfies F b → form (word b) w ≤ form (word x) w) :
    a (direction F hn hc w) = baseline F hn hc w + form (word x) w := by
  obtain ⟨he,hr⟩ := expose_at F hn hc hs w (1 + ∑ i, |w i|) (by linarith) x hx best
  exact (((criterion (binary_flagged L) hs pμ p ho).1.mp ok) _ (room.trans hr)).trans he

/-- A single score distinguishes SAT from UNSAT. Both cases have
at least the required number of co-winners. -/
theorem decide_sat (F : Formula n c) (hn : slots n c ≤ 4*L) (hc : need L (c+c) ≤ L)
    {μ : ℝ} (pμ : 1 < μ) (room : μ ≤ 2^((L-need L (c+c))+(4*L-slots n c)))
    {h} (hs : Supports (flagged L) h) {A f a}
    (p : Program _ A) (ho : (f,a) ∈ A)
    (ok : Fits (flagged L) f (fun x => mass (flagged L) h x = μ)) :
    let w := axis (bit n c) 1
    a (direction (guard F) hn hc w) = baseline (guard F) hn hc w +
      if ∃ y, Satisfies F y then 1 else 0 := by
  let w := axis (bit n c) 1
  have val (x : Bits (slots n c)) : form (word x) w =
      if x (bit n c) then 1 else 0 := by simp [w,word]
  dsimp only
  by_cases sat : ∃ y, Satisfies F y
  · rw [if_pos sat]
    obtain ⟨y,hy⟩ := sat
    obtain ⟨x,hx,hb,_⟩ := (switch_iff F y).mp hy
    have top : form (word x) w = 1 := by rw [val,hb]; rfl
    have opt := optimize (guard F) hn hc pμ room hs p ho ok w x hx (by
      intro b _
      rw [top,val]
      split <;> norm_num)
    rw [top] at opt
    exact opt
  · rw [if_neg sat]
    have top (b) (hb : Satisfies (guard F) b) : form (word b) w = 0 := by
      have off : b (bit n c) ≠ true :=
        fun e => sat ⟨_,(switch_iff F _).mpr ⟨b,hb,e,rfl⟩⟩
      rw [val,if_neg off]
    have opt := optimize (guard F) hn hc pμ room hs p ho ok w _ (always F)
      (fun b hb => (top _ hb).le.trans_eq (top _ (always F)).symm)
    rw [top _ (always F)] at opt
    exact opt

end
end Astra.Share
