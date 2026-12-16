import Unroll
import Transfers

/-!
Boolean certificates for both comparison problems. Exactly one binary
permutation matrix is accepted for each extension. A compiler turns the
tests into the same AND, NOT and constant circuits as the reduction.
-/
namespace Study003.Witness
open Compiler Gates Orders

variable {I J : Type} {n : ℕ}

inductive Tree (I : Type) where
  | var (i : I)
  | const (a : Bool)
  | inv (t : Tree I)
  | both (a b : Tree I)

namespace Tree

def eval (x : I → Bool) : Tree I → Bool
  | .var i => x i
  | .const a => a
  | .inv t => !t.eval x
  | .both a b => a.eval x && b.eval x

def size : Tree I → ℕ
  | .var _ => 0
  | .const _ => 1
  | .inv t => t.size + 1
  | .both a b => a.size + b.size + 1

structure Build (n : ℕ) where
  k : ℕ
  p : Circuit n k
  prev : Fin n → Fin k
  root : Fin k

def build : Tree I → {n : ℕ} → (I → Fin n) → Build n
  | .var i, n, r => ⟨n,.done,id,r i⟩
  | .const b, n, _ => ⟨n+1,.step (.const b) .done, Fin.succ, 0⟩
  | .inv t, _, r =>
      let a := t.build r
      ⟨a.k+1, join a.p (.step (.neg a.root) .done), Fin.succ ∘ a.prev, 0⟩
  | .both s t, _, r =>
      let a := s.build r
      let b := t.build (a.prev ∘ r)
      ⟨b.k+1, join a.p (join b.p (.step (.conj (b.prev a.root) b.root) .done)),
        Fin.succ ∘ b.prev ∘ a.prev, 0⟩

theorem build_size (t : Tree I) (r : I → Fin n) : (t.build r).k = n + t.size := by
  induction t generalizing n with
  | var => rfl
  | const => rfl
  | inv t ih => simp only [build, size, ih, add_assoc]
  | both a b ih₁ ih₂ => simp only [build, size, ih₁, ih₂, add_assoc]

theorem build_correct (t : Tree I) (r : I → Fin n) (x : Env n) :
    (∀ i, (t.build r).p.eval x ((t.build r).prev i) = x i) ∧
    (t.build r).p.eval x (t.build r).root = t.eval (x ∘ r) := by
  induction t generalizing n with
  | var => exact ⟨fun _ => rfl, rfl⟩
  | const => exact ⟨fun _ => rfl,rfl⟩
  | inv t ih =>
    obtain ⟨hp,he⟩ := ih r x
    simp only [build, join_eval, Circuit.eval, Function.comp_apply, Op.eval, eval]
    exact ⟨hp,congrArg Bool.not he⟩
  | both a b ih₁ ih₂ =>
    obtain ⟨ha,ea⟩ := ih₁ r x
    obtain ⟨hb,eb⟩ := ih₂ ((a.build r).prev ∘ r) ((a.build r).p.eval x)
    have h : (a.build r).p.eval x ∘ (a.build r).prev ∘ r = x ∘ r :=
      funext fun _ => ha _
    rw [h] at eb
    simp only [build, join_eval, Circuit.eval, Function.comp_apply, Op.eval, eval]
    refine ⟨fun i => (hb _).trans (ha i),?_⟩
    exact congrArg₂ Bool.and ((hb _).trans ea) eb

def all (p : J → Tree I) : List J → Tree I
  | [] => .const true
  | j :: js => .both (p j) (all p js)

theorem all_eval (x : I → Bool) (p : J → Tree I) (js : List J) :
    (all p js).eval x = true ↔ ∀ j ∈ js, (p j).eval x = true := by
  induction js with
  | nil => simp [all,eval]
  | cons j js ih => simp [all,eval,ih]

theorem all_size (p : J → Tree I) (js : List J) {b : ℕ} (h : ∀ j, (p j).size ≤ b) :
    (all p js).size ≤ 1 + js.length * (b+1) := by
  induction js with
  | nil => simp [all,size]
  | cons j js ih =>
    rw [all,size,List.length_cons,Nat.succ_mul]
    specialize h j
    omega


noncomputable section
open scoped Classical
variable [Fintype I]

/-- Every variable is a distinct witness bit. -/
def verifier (t : Tree I) : Verifier :=
  let a := t.build (Fintype.equivFin I)
  ⟨Fintype.card I, 1, ⟨a.k, a.p, fun _ => a.root⟩, ⟨1, .done, id⟩, 0, 0⟩

theorem verifier_check (t : Tree I) (x : Env (Fintype.card I)) :
    t.verifier.check x = t.eval (x ∘ Fintype.equivFin I) :=
  (build_correct t _ x).2

theorem verifier_count (t : Tree I) :
    t.verifier.count = Fintype.card {x : I → Bool // t.eval x = true} := by
  let e : Env (Fintype.card I) ≃ (I → Bool) :=
    Equiv.arrowCongr (Fintype.equivFin I).symm (Equiv.refl Bool)
  apply Fintype.card_congr
  exact e.subtypeEquiv (fun x => iff_of_eq (congrArg (· = true) (verifier_check t x)))

theorem verifier_count_congr {W : Type} [Fintype W] (t : Tree I)
    (e : W ≃ {x : I → Bool // t.eval x = true}) :
    t.verifier.count = Fintype.card W :=
  (verifier_count t).trans (Fintype.card_congr e.symm)

theorem verifier_bound (t : Tree I) :
    t.verifier.Bounded (Fintype.card I + t.size + 1) := by
  refine ⟨?_,Nat.succ_pos _,Nat.zero_le _⟩
  change (t.build (Fintype.equivFin I)).k ≤ _
  rw [build_size]
  omega

end
end Tree

noncomputable section
open scoped Classical
open Tree
variable {A : Type} [Fintype A]

abbrev Slot (A : Type) [Fintype A] := A × Fin (Fintype.card A)

def each (J : Type) [Fintype J] := (Finset.univ : Finset J).toList

@[simp] theorem each_mem [Fintype J] (j : J) : j ∈ each J := by simp [each]
@[simp] theorem each_len [Fintype J] : (each J).length = Fintype.card J := by simp [each]

/-- At least one rank is assigned to vertex a. -/
def assigned (a : A) : Tree (Slot A) :=
  .inv (all (fun i => .inv (.var (a,i))) (each _))

theorem assigned_iff (a : A) (x : Slot A → Bool) :
    (assigned a).eval x = true ↔ ∃ i, x (a,i) = true := by
  simp only [assigned,eval,Bool.not_eq_true']
  rw [← Bool.not_eq_true, all_eval]
  simp [eval]

def compatible (R : A → A → Prop) (a b : Slot A) : Prop :=
  (a.1 = b.1 ↔ a.2 = b.2) ∧ (R a.1 b.1 → a.2 < b.2)

def testPair (R : A → A → Prop) (z : Slot A × Slot A) : Tree (Slot A) :=
  if compatible R z.1 z.2 then .const true else .inv (.both (.var z.1) (.var z.2))

theorem testPair_iff (R : A → A → Prop) (z : Slot A × Slot A) (x : Slot A → Bool) :
    (testPair R z).eval x = true ↔ x z.1 = true → x z.2 = true → compatible R z.1 z.2 := by
  by_cases h : compatible R z.1 z.2
  · simp [testPair,h,eval]
  · cases ha : x z.1 <;> cases hb : x z.2 <;> simp [testPair,h,eval,ha,hb]

def matrix (R : A → A → Prop) : Tree (Slot A) :=
  .both (all assigned (each A)) (all (testPair R) (each _))

theorem matrix_iff (R : A → A → Prop) (x : Slot A → Bool) :
    (matrix R).eval x = true ↔ (∀ a, ∃ i, x (a,i) = true) ∧
      (∀ a b, x a = true → x b = true → compatible R a b) := by
  simp [matrix,eval,all_eval,assigned_iff,testPair_iff,Prod.forall]

theorem matrix_size (R : A → A → Prop) :
    (matrix R).size ≤
      (1 + Fintype.card A * (Fintype.card A * 2 + 3)) +
      (1 + (Fintype.card A * Fintype.card A) * (Fintype.card A * Fintype.card A) * 3) + 1 := by
  let n := Fintype.card A
  have ha (a : A) : (assigned a).size ≤ n*2 + 2 := by
    rw [assigned,size]
    apply Nat.succ_le_succ
    have h := all_size (I := Slot A) (fun i => .inv (.var (a,i))) (each _) (b := 1)
      (fun _ => le_rfl)
    rw [each_len,Fintype.card_fin] at h
    exact h.trans (by unfold n; omega)
  have ht (z : Slot A × Slot A) : (testPair R z).size ≤ 2 := by
    rw [testPair]
    split <;> simp [size]
  have h₁ := all_size assigned (each A) ha
  have h₂ := all_size (testPair R) (each _) ht
  simp only [each_len,Slot,Fintype.card_prod,Fintype.card_fin] at h₁ h₂
  exact Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _


def encode (R : A → A → Prop) (e : Ext R (Fintype.card A)) (a : Slot A) : Bool :=
  decide (e.val a.1 = a.2)

theorem encode_check (R : A → A → Prop) (e : Ext R (Fintype.card A)) :
    (matrix R).eval (encode R e) = true := by
  apply (matrix_iff _ _).mpr
  refine ⟨fun a => ⟨e.val a,by simp [encode]⟩,?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ ha hb
  simp [encode] at ha hb
  subst i
  subst j
  exact ⟨e.val.injective.eq_iff.symm, e.property a b⟩

/-- Bijection to an actual bit certificate, even for an inconsistent relation. -/
theorem encode_bijective (R : A → A → Prop) :
    Function.Bijective (fun e : Ext R (Fintype.card A) =>
      (⟨encode R e,encode_check R e⟩ : {x : Slot A → Bool // (matrix R).eval x = true})) := by
  constructor
  · intro e f h
    apply Subtype.ext
    apply Equiv.ext
    intro a
    have e' : encode R e (a,f.val a) = encode R f (a,f.val a) :=
      congrFun (congrArg Subtype.val h) _
    simpa [encode] using e'
  · rintro ⟨x,hx⟩
    obtain ⟨ha,hb⟩ := (matrix_iff _ _).mp hx
    choose f hf using ha
    have law (a b : A) := hb (a,f a) (b,f b) (hf a) (hf b)
    have inj : Function.Injective f := fun a b h => (law a b).1.mpr h
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, (Fintype.card_fin _).symm⟩)
    let w : Ext R (Fintype.card A) := ⟨e,fun a b => (law a b).2⟩
    refine ⟨w,Subtype.ext ?_⟩
    funext a
    obtain ⟨a,i⟩ := a
    change decide (f a = i) = x (a,i)
    by_cases h : f a = i
    · subst i
      simp [hf]
    · have h' : x (a,i) ≠ true :=
        fun hx => h ((hb (a,f a) (a,i) (hf a) hx).1.mp rfl)
      simp [h, Bool.eq_false_iff.mpr h']

/-- Both witness length and gate count are polynomial in the vertex count. -/
def bound (n : ℕ) := n*n + ((1+n*(n*2+3)) + (1+(n*n)*(n*n)*3) + 1) + 1

theorem certificate (R : A → A → Prop) :
    (matrix R).verifier.witnesses = Fintype.card A * Fintype.card A ∧
    (matrix R).verifier.Bounded (bound (Fintype.card A)) ∧
    (matrix R).verifier.count = Fintype.card (Ext R (Fintype.card A)) := by
  have hc : Fintype.card (Slot A) = Fintype.card A * Fintype.card A := by
    rw [Fintype.card_prod,Fintype.card_fin]
  refine ⟨hc,?_,?_⟩
  · have h := verifier_bound (matrix R)
    have h' := matrix_size R
    rw [hc] at h
    unfold Verifier.Bounded at h ⊢
    unfold bound
    omega
  · exact verifier_count_congr _ (Equiv.ofBijective _ (encode_bijective R))

theorem leaf_verifier (R : A → A → Prop) (p : A) :
    (matrix (leaf R p)).verifier.Bounded (bound (Fintype.card A + 1)) ∧
    (matrix (leaf R p)).verifier.count = Fintype.card (Ext (leaf R p) (Fintype.card A + 1)) := by
  simpa only [Fintype.card_option] using (certificate (leaf R p)).2

theorem order_verifier (R : A → A → Prop) (p q : A) :
    (matrix (requireBefore R p q)).verifier.Bounded (bound (Fintype.card A)) ∧
    (matrix (requireBefore R p q)).verifier.count = beforeCount R p q := by
  simpa only [required_count] using (certificate (requireBefore R p q)).2

#print axioms build_correct
#print axioms encode_bijective
#print axioms certificate
#print axioms leaf_verifier
#print axioms order_verifier
end
end Study003.Witness
