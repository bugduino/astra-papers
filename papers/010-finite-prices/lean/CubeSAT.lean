import CubeLaw
namespace Astra.Finite
noncomputable section
set_option synthInstance.maxSize 4096
open Classical Finset CNF
variable {X I P D U : Type} [Fintype X] [Fintype I] [Fintype P]
  [Fintype D] [Fintype U] [Nonempty X] {H m L N n c i : ℕ}

def lockExtra (U I P : Type) (h : 5*L+1 ≤ m) (j : Fix L) : Layout I U P (Fin m) :=
  .inr (.inr (pins h j))

section
lemma tag_entry {T : Type} [Fintype T] (A : X → Data I P D H) (tag : X ↪ (U → Bool))
    (extra : (T → Bool) → Prop) (a : X) (y : I → Bool) (z : T → Bool) (hz : extra z) :
    word (Sum.elim y (Sum.elim (Sum.elim (tag a) ((A a).report y)) z)) ∈ tagged A tag extra :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hz,a,rfl⟩,rfl⟩

theorem tagged_extension (A : X → Data I P D H) (tag : X ↪ (U → Bool))
    (h : 5*L+1 ≤ m) (F : CNF.Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) :
    (pinned (tagged A tag (flagTest h)) (lockExtra U I P h) (lock (CNF.encode F hn hc))).Nonempty ↔
      ∃ x, Satisfies F x := by
  let q := CNF.encode F hn hc
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨ha,hv⟩ := mem_filter.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    let x := fun t => y (.inr (.inr t))
    have hh := ((flag_locked h q x (word_inj hv)).mp (mem_filter.mp hy).2.1).2
    exact ⟨_,(parse_encode F hn hc _).mp hh⟩
  · rintro ⟨x,hx⟩
    let z := pad hn x
    let b := CNF.fill q z m
    obtain ⟨hs,ha,ht⟩ := filled h q z
    have hh : flagTest h b := by
      refine (flag_locked h q b hs).mpr ⟨ht,?_⟩
      change parse (CNF.encode F hn hc) (CNF.fill q z m ∘ _)
      rw [ha,parse_encode,pad_spec]
      exact hx
    let a := Classical.arbitrary X
    let y : I → Bool := fun _ => false
    let w := Sum.elim y (Sum.elim (Sum.elim (tag a) ((A a).report y)) b)
    exact ⟨word w,mem_filter.mpr ⟨tag_entry A tag (flagTest h) a y b hh,congrArg word hs⟩⟩

end
namespace Cubic
theorem Setup.extension (s : Setup i) (space : 4096*M i ≤ N)
    (F : CNF.Formula n c) (hn : n ≤ 4*M i) (hc : need (M i) c ≤ M i) :
    let h : 5*M i+1 ≤ N - (M i + 2048*M i + Fintype.card (Cubic.P i)) :=
      by simpa only [T,Fintype.card_fin] using (full space).2
    (pinned (s.family space) (lockExtra (Cubic.U i) (Cubic.I i) (Cubic.P i) h) (lock (CNF.encode F hn hc))).Nonempty ↔
      ∃ x, Satisfies F x := by
  intro h
  exact tagged_extension s.data s.tag h F hn hc
#print axioms Setup.extension
end Cubic
end
end Astra.Finite
