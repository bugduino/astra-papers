import Readout

namespace Astra.Share
noncomputable section
open Classical Finset CNF
variable {I : Type} {q : ℕ} {A : Set (Fn I)} {f a : Fn I}

lemma tracked (p : Positive I q A) : ∀ f ∈ A, ∃ a, Tracks f a := by
  induction p with
  | start => simp
  | var _ i ih =>
    refine Set.forall_mem_insert.mpr ⟨?_,ih⟩
    exact ⟨_,(Program.input (.start) i).tracks _ (Set.mem_insert _ _)⟩
  | @const _ _ _ c hc ih =>
    refine Set.forall_mem_insert.mpr ⟨?_,ih⟩
    exact ⟨_,(Program.const (.start) c hc).tracks _ (Set.mem_insert _ _)⟩
  | mul _ h k ih =>
    obtain ⟨u,hu⟩ := ih _ h
    obtain ⟨v,hv⟩ := ih _ k
    exact Set.forall_mem_insert.mpr ⟨⟨_,hu.mul hv⟩,ih⟩
  | div _ h k ih =>
    obtain ⟨u,hu⟩ := ih _ h
    obtain ⟨v,hv⟩ := ih _ k
    exact Set.forall_mem_insert.mpr ⟨⟨_,hu.div hv⟩,ih⟩
  | add _ h k ih =>
    obtain ⟨u,hu⟩ := ih _ h
    obtain ⟨v,hv⟩ := ih _ k
    exact Set.forall_mem_insert.mpr ⟨⟨_,hu.add hv⟩,ih⟩

lemma shadow [Fintype I] (p : Positive I q A) (hf : f ∈ A) :
    ∃ l a, Network l a ∧ l.length = q ∧ Tracks f a := by
  obtain ⟨S,⟨l,hl,hlen⟩,hk⟩ := p.compile
  obtain ⟨b,hb,hr⟩ := hk _ hf
  obtain ⟨a,ha⟩ := tracked p _ hf
  have he : a = b := by
    funext x
    obtain ⟨C,hC⟩ := ha.bounded
    obtain ⟨B,hB⟩ := hr x
    have e (t : ℝ) (ht : 0 ≤ t) : |t*a x - t*b x| ≤ C+B := by
      have hh := hC (t • x)
      rw [ha.hom x t ht,abs_sub_comm] at hh
      exact (abs_sub_le _ _ _).trans (add_le_add hh (hB t ht))
    exact le_antisymm (slope_le (C:=C+B) (fun t ht => by linarith [(abs_le.mp (e t ht)).2]))
      (slope_le (C:=C+B) (fun t ht => by linarith [(abs_le.mp (e t ht)).1]))
  subst b
  exact ⟨l,_,⟨S,hl,hb⟩,hlen,ha⟩

variable {n c L : ℕ}
def solutions (F : Formula n c) := (univ.filter (Satisfies F)).image word

lemma solutions_iff (F : Formula n c) (z : V (Fin n)) :
    z ∈ solutions F ↔ ∃ x, Satisfies F x ∧ z = word x := by
  simp [solutions,mem_image,eq_comm]

def Needs (F : Formula n c) (k : ℕ) :=
  (solutions F).Nonempty ∧ ∀ l a, Network l a → Supports (solutions F) a → k ≤ l.length

/-- Send the prefix priority to infinity after freezing the circuit.
The projected network never has to compute the objective's norm. -/
theorem transfer (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    {μ : ℝ} (pμ : 1 < μ) (room : μ ≤ 2^((L-need L c)+(4*L-n)))
    {h} (hs : Supports (flagged L) h) {B g} (p : Positive _ q B) (ho : g ∈ B)
    (ok : Fits (flagged L) g (fun x => mass (flagged L) h x = μ))
    {k : ℕ} (req : Needs F k) : k ≤ q := by
  obtain ⟨l,a,⟨S,hl,ha⟩,hlen,ht⟩ := shadow p ho
  have ties := on_ties (binary_flagged L) hs ht (on_cap (binary_flagged L) hs ht pμ ok)
  obtain ⟨l',Y,hr,cut,len⟩ := hl.push (.empty _ (priority F hn hc))
  obtain ⟨b,hb,hb'⟩ := cut.read ha
  have net : Network l' b := ⟨Y,hr,hb⟩
  suffices sup : Supports (solutions F) (b ∘ extend (active hn)) by
    have hlen' := req.2 _ _ (net.project (active hn)) sup
    rw [List.length_map] at hlen'
    omega
  intro w
  obtain ⟨v,hv,hmax⟩ := (solutions F).exists_max_image (fun z => form z w) req.1
  obtain ⟨x,hx,rfl⟩ := (solutions_iff F v).mp hv
  have best (z) (hz : Satisfies F z) : form (word z) w ≤ form (word x) w :=
    hmax _ ((solutions_iff F _).mpr ⟨z,hz,rfl⟩)
  obtain ⟨r,hR⟩ := hb' (extend (active hn) w)
  let T := max r (∑ i, |w i|) + 1
  have line (t : ℝ) (hT : T ≤ t) : t*a (priority F hn hc) + b (extend (active hn) w) =
      t*ideal F hn hc + form (word x) w := by
    have hr' : r ≤ t := le_trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hT
    have hw : (∑ i, |w i|) < t := lt_of_lt_of_le ((le_max_right _ _).trans_lt (lt_add_one _)) hT
    obtain ⟨e,j⟩ := expose_at F hn hc hs w t hw x hx best
    exact (hR _ hr').symm.trans ((ties _ (room.trans j)).trans e)
  have e0 := line T le_rfl
  have e1 := line (T+1) (le_add_of_nonneg_right zero_le_one)
  have e : a (priority F hn hc) = ideal F hn hc := by linarith
  rw [e] at e0
  have eq := add_left_cancel e0
  exact ⟨fun z hz => (hmax _ hz).trans_eq eq.symm,_,hv,eq.symm⟩

end
end Astra.Share
