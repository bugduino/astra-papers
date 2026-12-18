import Flagged
namespace Astra.Cert
noncomputable section
open Classical Finset
abbrev Wire (X : Type) := X → Bool
abbrev State (X : Type) := Wire X → Bool
abbrev Pred (X : Type) := X → State X → Prop
abbrev Clause (X : Type) := Fin 3 → Bool × Wire X
variable {X J : Type} {P Q R S : Pred X} {n m t : ℕ}

def Holds (A : Finset (Clause X)) (e : State X) : Prop :=
  ∀ c ∈ A, ∃ i, e (c i).2 ≠ (c i).1

def ev (x : X) : State X := fun f => f x
def Knows (f : Wire X) : Pred X := fun x e => e f = f x
def All (f : J → Pred X) : Pred X := fun x e => ∀ j, f j x e
def Both (P Q : Pred X) : Pred X := fun x e => P x e ∧ Q x e

/-- At most n three-literal clauses. Every true evaluation is allowed.
Once the input wires are known, all satisfying extensions give the
required conclusion, including extensions that assign unused wires freely. -/
def Proves (P Q : Pred X) (n : ℕ) :=
  ∃ A : Finset (Clause X), A.card ≤ n ∧ (∀ x, Holds A (ev x)) ∧
    ∀ x e, P x e → Holds A e → Q x e

lemma holds_union (A B : Finset (Clause X)) (e : State X) :
    Holds (A ∪ B) e ↔ Holds A e ∧ Holds B e := by
  simp only [Holds,mem_union,or_imp,forall_and]

theorem trivial_step (h : ∀ x e, P x e → Q x e) : Proves P Q 0 :=
  ⟨∅,by simp,fun _ _ hc => False.elim (by simpa using hc),fun x e hp _ => h x e hp⟩

theorem Proves.weaken (h : Proves P Q n) (hm : n ≤ m) : Proves P Q m := by
  obtain ⟨A,ha,hA,h⟩ := h
  exact ⟨A,ha.trans hm,hA,h⟩

theorem Proves.pre (h : Proves P Q n) (hr : ∀ x e, R x e → P x e) : Proves R Q n := by
  obtain ⟨A,ha,hA,h⟩ := h
  exact ⟨A,ha,hA,fun x e hp => h _ _ (hr _ _ hp)⟩

theorem Proves.post (h : Proves P Q n) (hr : ∀ x e, P x e → Q x e → R x e) : Proves P R n := by
  obtain ⟨A,ha,hA,h⟩ := h
  exact ⟨A,ha,hA,fun x e hp he => hr _ _ hp (h x e hp he)⟩

theorem Proves.next (h : Proves P Q n) (g : Proves Q R m) : Proves P R (n+m) := by
  obtain ⟨A,ha,hA,h⟩ := h
  obtain ⟨B,hb,hB,g⟩ := g
  refine ⟨A ∪ B,(card_union_le _ _).trans (Nat.add_le_add ha hb),
    fun x => (holds_union _ _ _).mpr ⟨hA x,hB x⟩,?_⟩
  intro x e hp he
  obtain ⟨he,hf⟩ := (holds_union _ _ _).mp he
  exact g _ _ (h _ _ hp he) hf

theorem Proves.keep (h : Proves P Q n) : Proves P (Both P Q) n :=
  h.post (fun _ _ hp hq => ⟨hp,hq⟩)

theorem Proves.join (h : Proves P Q n) (g : Proves P R m) : Proves P (Both Q R) (n+m) := by
  exact h.keep.next ((g.pre (R:=Both P Q) (fun _ _ hv => hv.1)).post
    (fun _ _ hv hr => ⟨hv.2,hr⟩))

theorem parallel [Fintype J] (f : J → Pred X) (hp : ∀ j, Proves P (f j) n) :
    Proves P (All f) (Fintype.card J*n) := by
  choose A ha hb hc using hp
  refine ⟨univ.biUnion A,?_,?_,?_⟩
  · apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul univ (fun j => (A j).card) n (fun j _ => ha j)
  · intro x c h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact hb j x c hj
  · intro x e hx he j
    exact hc j x e hx (fun c h => he c (mem_biUnion.mpr ⟨j,mem_univ _,h⟩))

def rule (a b c : Wire X) (u v w : Bool) : Clause X := fun i =>
  if i.val = 0 then (u,a) else if i.val = 1 then (v,b) else (w,c)

lemma rule_iff (a b c : Wire X) (u v w : Bool) (e : State X) :
    (∃ i, e (rule a b c u v w i).2 ≠ (rule a b c u v w i).1) ↔
      ¬ (e a = u ∧ e b = v ∧ e c = w) := by
  simp [Fin.exists_fin_succ,rule]
  tauto

lemma binary (a b : Wire X) (f : Bool → Bool → Bool) :
    Proves (Both (Knows a) (Knows b)) (Knows (fun x => f (a x) (b x))) 4 := by
  let c := fun x => f (a x) (b x)
  let r (p : Bool × Bool) := rule a b c p.1 p.2 (!(f p.1 p.2))
  refine ⟨univ.image r,card_image_le.trans (by simp),?_,?_⟩
  · intro x z hz
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hz
    apply (rule_iff _ _ _ _ _ _ _).mpr
    change ¬ (a x = u ∧ b x = v ∧ f (a x) (b x) = !(f u v))
    rintro ⟨rfl,rfl,h⟩
    simp at h
  · intro x e h he
    have hh := (rule_iff _ _ _ _ _ _ _).mp
      (he (r (a x,b x)) (mem_image_of_mem _ (mem_univ _)))
    have hn : e c ≠ !(f (a x) (b x)) := fun h' => hh ⟨h.1,h.2,h'⟩
    change e c = f (a x) (b x)
    exact (by decide : ∀ u v : Bool, u ≠ (!v) → u = v) _ _ hn

lemma constant (X : Type) (v : Bool) :
    Proves (fun (_ : X) _ => True) (Knows (fun _ => v)) 1 := by
  let z : Wire X := fun _ => v
  refine ⟨{rule z z z (!v) (!v) (!v)},by simp,?_,?_⟩
  · intro x c hc
    rw [mem_singleton.mp hc,rule_iff]
    simp [ev,z]
  · intro x e _ he
    have hh := (rule_iff _ _ _ _ _ _ _).mp (he _ (mem_singleton_self _))
    change e z = v
    cases hv : e z <;> cases v <;> simp_all

#print axioms binary
#print axioms parallel
end
end Astra.Cert
