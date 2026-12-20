import Switch

/-! Only the used address bits and the flag are prescribed. The two
unused tails vary independently and every extension is counted once. -/
namespace Astra.Share
noncomputable section
open Classical Finset CNF
variable {L n c : ℕ}

def places (hc : need L c ≤ L) : Fix (need L c) → Fin (5*L+1) :=
  Sum.elim (fun i => pins (L:=L) le_rfl (.inl (Fin.castLE hc i)))
    (fun j => pins (L:=L) le_rfl (.inr j))

def pattern (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) :=
  lock (encode F hn hc ∘ Fin.castLE hc)

def active (hn : n ≤ 4*L) := assignment (L:=L) le_rfl ∘ Fin.castLE hn

lemma agrees (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L)
    (q : Bits L) (hq : q ∘ Fin.castLE hc = encode F hn hc ∘ Fin.castLE hc)
    (x : Bits (4*L)) : parse q x ↔ Satisfies F (x ∘ Fin.castLE hn) := by
  have hw (o t : ℕ) (h : o+t ≤ need L c) :
      window q o t = window (encode F hn hc) o t := by
    funext j
    have hl : o+j.val < need L c := by omega
    simp only [window,dif_pos (hl.trans_le hc)]
    exact congrFun hq ⟨o+j.val,hl⟩
  have h1 := (windows ((header L).put (initial L c (clauses_fit hc)))
    ((clauses L c).put (digits F hn)) hc).1
  change window (encode F hn hc) 0 (front L) = _ at h1
  rw [← parse_encode F hn hc]
  unfold parse
  rw [hw 0 (front L) (by unfold need; omega),h1,(header L).law]
  change (_ ∧ body ((clauses L c).get (window q (front L + 0) (c*stride L))) x) ↔
    (_ ∧ body ((clauses L c).get (window (encode F hn hc) (front L + 0) (c*stride L))) x)
  rw [add_zero,hw _ _ le_rfl]

lemma sound (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) {y}
    (hy : y ∈ flagged L) (hit : y ∘ places hc = word (pattern F hn hc)) :
    ∃ x, Satisfies F x ∧ y ∘ active hn = word x := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have he : z ∘ places hc = pattern F hn hc := word_inj hit
  have flag : z (pins (L:=L) le_rfl (.inr 0)) = true := congrFun he (.inr 0)
  have ok := (mem_filter.mp hz).2
  rcases ok with rfl|⟨_,_,hp⟩
  · contradiction
  exact ⟨_,(agrees F hn hc _ (funext fun i => congrFun he (.inl i)) _).mp hp,rfl⟩

def appendTail {m : ℕ} (h : n ≤ m) (x : Bits n) (y : Bits (m-n)) : Bits m :=
  fun i => if hi : i.val < n then x ⟨i.val,hi⟩ else y ⟨i.val-n,by omega⟩

lemma initial_bits {m} (h : n ≤ m) (x : Bits n) (y : Bits (m-n)) :
    appendTail h x y ∘ Fin.castLE h = x := by
  funext i
  simp [appendTail,i.isLt]

lemma tails_inj {m} (h : n ≤ m) (x : Bits n) : Function.Injective (appendTail h x) := by
  intro u v e
  funext i
  have he := congrFun e ⟨n+i.val,by omega⟩
  simpa [appendTail,show ¬ n+i.val < n by omega] using he

def copies (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (x : Bits n) :=
  (flagged L).filter (fun y => y ∘ places hc = word (pattern F hn hc) ∧ y ∘ active hn = word x)

theorem many (F : Formula n c) (hn : n ≤ 4*L) (hc : need L c ≤ L) (x : Bits n)
    (hx : Satisfies F x) : 2^((L-need L c)+(4*L-n)) ≤ (copies F hn hc x).card := by
  let input := encode F hn hc ∘ Fin.castLE hc
  let U := Bits (L-need L c) × Bits (4*L-n)
  let q (u : U) := appendTail hc input u.1
  let a (u : U) := appendTail hn x u.2
  let z (u : U) := fill (q u) (a u) (5*L+1)
  have key (u : U) : z u ∘ places hc = pattern F hn hc := by
    have hs := (filled (L:=L) le_rfl (q u) (a u)).1
    funext i
    cases i with
    | inl j =>
      exact (congrFun hs (.inl (Fin.castLE hc j))).trans
        (congrFun (initial_bits hc input u.1) j)
    | inr j => exact congrFun hs (.inr j)
  have valid (u : U) : word (z u) ∈ copies F hn hc x := by
    obtain ⟨hs,ha,ht⟩ := filled (L:=L) le_rfl (q u) (a u)
    have hv : flagTest (L:=L) le_rfl (z u) := by
      refine (flag_locked _ (q u) _ hs).mpr ⟨ht,?_⟩
      rw [ha,agrees F hn hc _ (initial_bits hc input u.1),initial_bits]
      exact hx
    have he : z u ∘ active hn = x :=
      (congrArg (fun y => y ∘ Fin.castLE hn) ha).trans (initial_bits hn x u.2)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩,
      congrArg word (key u),congrArg word he⟩
  have hi : Function.Injective (fun u : U => (⟨word (z u),valid u⟩ : ↥(copies F hn hc x))) := by
    intro u v e
    have eq : z u = z v := word_inj (congrArg Subtype.val e)
    obtain ⟨ku,au,_⟩ := filled (L:=L) le_rfl (q u) (a u)
    obtain ⟨kv,av,_⟩ := filled (L:=L) le_rfl (q v) (a v)
    refine Prod.ext (tails_inj hc input ?_) (tails_inj hn x ?_)
    · have kk : lock (q u) = lock (q v) := ku.symm.trans
        ((congrArg (fun y => y ∘ pins (L:=L) le_rfl) eq).trans kv)
      exact funext fun i => congrFun kk (.inl i)
    · exact au.symm.trans ((congrArg (fun y => y ∘ assignment (L:=L) le_rfl) eq).trans av)
  simpa [U,Bits,Fintype.card_fun,pow_add] using Fintype.card_le_of_injective _ hi

end
end Astra.Share
