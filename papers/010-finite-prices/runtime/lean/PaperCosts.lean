import BitFunctional
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

open Astra Astra.Finite
noncomputable section
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 16000
open Classical

/-- A direct interface using the theorem's N,B and an arbitrary externally
    supplied tape of precisely the requested length. Output position j is
    the radix index of j. A word of n integers is recoverable from the tape. -/
def Produces {I X : Type} [Radix I] [Fintype X] (s : Sampler) (P : ℕ → ℕ)
    (n b : ℕ) (draw : Fair X → I → ℝ) :=
  ∀ tape : {z : Word // z.length = bitsFor X},
    ∃ f : ℕ → ℤ, (∃ t ≤ P (n+b), Meter.Sample s (marks n) (marks b) tape.val (stream f n) t) ∧
      parseMany n (stream f n) = ((List.range n).map f,[]) ∧
      ∀ j, Radix.key I j < n ∧
        (f (Radix.key I j) : ℝ) = draw ((fairTape _).symm tape) j

lemma produce {I X : Type} [Radix I] [Fintype I] [Fintype X] {s : Sampler} {P : ℕ → ℕ}
    {n b : ℕ} {draw : Fair X → I → ℝ} (h : Fintype.card I = n)
    (q : ∀ a : Fair X, ∃ f : ℕ → ℤ, SampleRun s (marks n) (marks b)
      (pad (bitsFor X) a.val) (stream f n) (P (n+b)) ∧
      parseMany n (stream f n) = ((List.range n).map f,[]) ∧
      ∀ j, (f (Radix.key I j) : ℝ) = draw a j) : Produces s P n b draw := by
  intro tape
  obtain ⟨f,u,v,w⟩ := q ((fairTape _).symm tape)
  have he := congrArg Subtype.val ((fairTape _).apply_symm_apply tape)
  rw [←he]
  refine ⟨f,Meter.sampler u,v,fun j => ⟨?_,w j⟩⟩
  exact (Radix.code j).isLt.trans_le ((rsize _).trans h).le

theorem tableUnary : ∃ s P, Poly P ∧ ∀ n b : ℕ, ∀ big : 4096*Cubic.M 0 ≤ n, ∀ h : n ≤ b,
    Produces s P n b (Cubic.draw (Cubic.index_spec big).1 h) := by
  obtain ⟨s,P,p,u⟩ := tableBits
  refine ⟨s,P,p,fun n b big h => produce (Cubic.full (Cubic.index_spec big).1).1 ?_⟩
  intro a
  obtain ⟨f,g,r,v⟩ := u ⟨⟨n,b,big⟩,a⟩
  exact ⟨f,g,r,fun j => (v h j).2⟩

theorem localUnary : ∃ s P, Poly P ∧ ∀ n b : ℕ, 4096*Cubic.M 0 ≤ n → n ≤ b →
    Produces s P n b (Fixed.roll (Cubic.index n) n b) := by
  obtain ⟨s,P,p,u⟩ := localBits
  refine ⟨s,P,p,fun n b big _ => produce (Fixed.dimension (Cubic.index_spec big).1) ?_⟩
  intro a; exact u ⟨⟨n,b,big⟩,a⟩

open Astra.Finite.Packed
theorem satUnary : ∃ s P, Poly P ∧ ∃ L₀, ∀ L ≥ L₀,
    ∃ (hi : Packed.Fits Packed.constant L (Packed.index Packed.constant L))
      (ho : Fixed.factor L * Fixed.dist (Fixed.index L) ≤ L),
    ∀ B, ∀ h : 5*L+1 ≤ B, Produces s P (5*L+1) B (Packed.draw hi ho h) := by
  obtain ⟨s,P,p,u⟩ := satBits
  obtain ⟨L₀,r⟩ := Packed.main (sub_one_lt Bank.alpha) (sub_one_lt Packed.beta)
  refine ⟨s,P,p,L₀,?_⟩
  intro L h
  obtain ⟨hi,ho,_⟩ := r L h
  refine ⟨hi,ho,?_⟩
  intro B len
  apply produce (Fintype.card_fin _)
  intro a
  obtain ⟨f,g,d,v⟩ := u ⟨⟨L,B,hi,ho⟩,a⟩
  exact ⟨f,g,d,fun j => (v len j).2⟩
/-- The measured membership program reads a single padded data tape. -/
def Recognizes {α : Type} (n : α → ℕ) {I : α → Type} [∀ x,Radix (I x)]
    (v : ∀ x,I x → Bool) (P : α → Prop) : Prop :=
  ∃ c p, Poly p ∧ ∀ x, ∃ t ≤ p (n x), Meter.Decide c (pad (n x) (Radix.key _ (v x)))
    (if P x then [true] else []) t

lemma recognize {α : Type} {n : α → ℕ} {I : α → Type} [∀ x,Radix (I x)]
    {v : ∀ x,I x → Bool} {P : α → Prop} (d : Decides n v P) : Recognizes n v P := by
  obtain ⟨c,p,h,u⟩ := d
  exact ⟨c,p,h,fun x => Meter.test (u x)⟩

theorem flagReader : Recognizes FlagJob.n FlagJob.w (fun x => word x.w ∈ CNF.flagged x.l) :=
  recognize flagBits
theorem localReader : Recognizes WordJob.n WordJob.word (fun x => Fixed.formula x.word) :=
  recognize localTestBits
theorem tableReader : Recognizes tableLength (I:=tableFamily) (fun x => x.2)
    (fun x => word x.2 ∈ (Cubic.canonical (Cubic.index x.1.val)).family (Cubic.index_spec x.1.property).1) :=
  recognize tableTestBits
#print axioms tableUnary
#print axioms localUnary
#print axioms satUnary
end
end PriceTime.Binary
