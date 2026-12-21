import LocalSampler
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i N : α → ℕ}
lemma localCheck {v : ∀ x, Fixed.Domain (i x) (N x) → Bool}
    (p : Fast Γ i) (s : Small Γ i) (n : Fast Γ N) (sn : Small Γ N)
    (fit : ∀ x, Fixed.fit (i x) (N x)) (h : Fast Γ (fun x => Radix.key _ (v x))) :
    Test Γ (fun x => word (v x) ∈ Fixed.language (i x) (N x)) := by
  have he (x : α) : Radix.size (Fixed.Domain (i x) (N x)) = N x :=
    (rsize _).trans (Fixed.dimension (fit x))
  have a : Domain Γ (fun x => Fixed.Domain (i x) (N x)) :=
    ⟨n.congr fun x => (he x).symm,sn.mono fun x => (he x).le,fun x => by
      rw [he]; exact lt_of_lt_of_le (Nat.mul_pos (by decide) (Cubic.mp _)) (fit x)⟩
  have m : Small Γ (fun x => Fixed.M (i x)) := sn.mono fun x => (Fixed.room (fit x)).2.1
  obtain ⟨dm,dq,sz⟩ := Fixed_m p s m
  have dp := dq.prod (Domain.fixed _ (Fin 15))
  let y (x : α) := v x ∘ Fixed.primary (i x) (N x)
  have ys : Fast Γ (fun x => Radix.key _ (y x)) := by
    apply dm.tabulate y (.num 2)
    intro β Δ g e j k
    let l := fun z => Fixed.primary (i (g z)) (N (g z)) (j z)
    have kl : Fast Δ (fun z => Radix.key _ (l z)) := by
      simp only [l,Fixed.primary,keyInl]; exact k
    exact Fast.entry (v:=fun z => v (g z)) (i:=l) (e.fast h) kl
      (e.fast a.length) (e.small a.bound) (.num 2)
  have actual : Fast Γ (fun x => Radix.key _ (v x ∘ Fixed.field (i x) (N x))) := by
    apply dp.tabulate _ (.num 2)
    intro β Δ g e j k
    let l := fun z => Fixed.field (i (g z)) (N (g z)) (j z)
    have kl : Fast Δ (fun z => Radix.key _ (l z)) := by
      simp only [l,Fixed.field,keyInl,keyInr]; exact (e.fast dm.length).add k
    exact Fast.entry (v:=fun z => v (g z)) (i:=l) (e.fast h) kl
      (e.fast a.length) (e.small a.bound) (.num 2)
  have want : Fast Γ (fun x => Radix.key _ ((Fixed.instanceData (i x)).report (y x))) := by
    apply dp.tabulate _ (.num 2)
    intro β Δ g e j k
    refine groupReport (G:=fun z => Fixed.fixed (i (g z))) (v:=fun z => y (g z)) (j:=j)
      (dm.extend e) ?_ (e.fast ys) k
    intro γ Ξ f w; exact fixedRows p s sz (e.comp w)
  apply (actual.eq want).iff
  intro x; rw [(Radix.inj _).eq_iff]
  unfold Fixed.language
  constructor
  · intro j; exact mem_image.mpr ⟨v x,mem_filter.mpr ⟨mem_univ _,j⟩,rfl⟩
  · intro j; obtain ⟨z,hz,hv⟩ := mem_image.mp j
    rw [word_inj hv] at hz
    exact (mem_filter.mp hz).2

lemma inputBound {A : Type} [Radix A] (x : A → Bool) :
    width (Radix.key _ x) ≤ Radix.size A + 1 := by
  apply width_le
  have e : Radix.size (A → Bool) = 2^Radix.size A := (arrSize A Bool).trans rfl
  exact (lt_of_lt_of_eq (Radix.code x).isLt e).le

theorem inputWord {A : α → Type} [∀ x, Radix (A x)] {v : ∀ x, A x → Bool}
    (read : ∀ x, (Γ.args x)[1]?.getD 0 = Radix.key _ (v x))
    (s : Small Γ (fun x => Radix.size (A x))) : Fast Γ (fun x => Radix.key _ (v x)) :=
  Fast.arg 1 read ((s.add (.num 1)).mono fun x => inputBound (v x))
#print axioms inputWord

def wordCtx (N : α → ℕ) (A : α → Type) [∀ x, Radix (A x)] (v : ∀ x, A x → Bool) : Ctx α :=
  ⟨N, fun x => [N x, Radix.key _ (v x)]⟩
lemma supplied {A : α → Type} [∀ x, Radix (A x)] (v : ∀ x, A x → Bool)
    (len : ∀ x, Radix.size (A x) = N x) :
    Fast (wordCtx N A v) (fun x => Radix.key _ (v x)) :=
  inputWord (A:=A) (v:=v) (fun _ => rfl) ((Small.size _).mono fun x => (len x).le)

theorem readJob (v : ∀ x, Fixed.Domain (i x) (N x) → Bool)
    (fit : ∀ x, Fixed.fit (i x) (N x)) :
    Fast (wordCtx N _ v) (fun x => Radix.key _ (v x)) :=
  supplied v fun x => (rsize _).trans (Fixed.dimension (fit x))
#print axioms readJob

structure WordJob where
  n : ℕ
  big : 4096*Cubic.M 0 ≤ n
  word : Fixed.Domain (Cubic.index n) n → Bool
abbrev testIn := wordCtx WordJob.n _ WordJob.word
theorem commandLocal : Test testIn (fun x => word x.word ∈ Fixed.language (Cubic.index x.n) x.n) := by
  have s : Small testIn WordJob.n := Small.size _
  have n : Fast testIn WordJob.n := Fast.arg 0 (fun _ => rfl) s.widths
  have fit (x : WordJob) : Fixed.fit (Cubic.index x.n) x.n := (Cubic.index_spec x.big).1
  exact localCheck (v:=WordJob.word) (n.table s) s.table n s fit (readJob WordJob.word fit)
#print axioms commandLocal
theorem localTest : Test testIn (fun x => Fixed.formula x.word) :=
  commandLocal.iff fun x => Fixed.exact_cnf x.word
#print axioms localTest
end
end PriceTime
