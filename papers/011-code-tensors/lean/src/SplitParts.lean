import SplitLocal
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {L Q : Type} [DecidableEq L] [Fintype L] [Fintype Q] [Nonempty Q] {n : ℕ}

def contractInput (z : Bra Q n) (x : Input Q (L → Q) n) : ArrayOn L Q := fun a => consume z (x a)
def Kills (z : Bra Q n) (s : Fin n → Prop) (f : labels Q n → ℂ) :=
  ∀ g, localOn (fun i => ¬s i) g → consume z (fun a => f a * g a) = 0

def handles (x : Input Q (L → Q) n) (s : Fin n → Prop) (f : labels Q n → ℂ) :=
  (∃ i, s i) ∧ localOn s f ∧ ∀ z, Kills z s f →
    ∃ U : Finset L, Proper U ∧ Across U (contractInput z x)

variable {S : Finset L} {s : Fin n → Prop} {u : Input Q (L → Q) n}

omit [Fintype Q] [Nonempty Q] [Fintype L] [DecidableEq L] in
theorem depends.local_aux (h : depends S s u) (y : L → Q) : localOn s (u y) :=
  fun _ _ he => h y y _ _ rfl he

omit [Fintype Q] [Fintype L] in
theorem depends.function (h : depends S s u) :
    ∃ f : (↥S → Q) → labels Q n → ℂ, ∀ y, u y = f (readRows S y) := by
  let q := Classical.arbitrary Q
  let ext (t : ↥S → Q) (i : L) := if h : i ∈ S then t ⟨i,h⟩ else q
  refine ⟨fun t => u (ext t),fun y => funext fun a => h _ _ a a ?_ (fun _ _ => rfl)⟩
  funext i
  simp [ext,readRows,i.property]

theorem separate (h : depends S s u) {v : Input Q (L → Q) n}
    (k : depends Sᶜ (fun i => ¬s i) v) (z : Bra Q n) :
    Across S (contractInput z (fun y b => u y b * v y b)) := by
  obtain ⟨f,hf⟩ := h.function
  obtain ⟨g,hg⟩ := k.function
  let q := Classical.arbitrary Q
  refine ⟨fun a => part q s z (f a),fun b => part q (fun i => ¬s i) z (g b),?_⟩
  intro y
  rw [contractInput,consume_product q z s _ _ (h.local_aux y) (k.local_aux y),hf y,hg y]

theorem stationary_only (hl : 2 ≤ Fintype.card L) (h : depends S s u)
    (none : ¬ S.Nonempty) (active : ∃ i, s i)
    {v : Input Q (L → Q) n} (k : depends Sᶜ (fun i => ¬s i) v) :
    ∃ s f, handles (fun y b => u y b * v y b) s f := by
  let y₀ := fun _ : L => Classical.arbitrary Q
  have E (y : L → Q) : u y = u y₀ := by
    funext a
    apply h _ _ _ _ _ (fun _ _ => rfl)
    exact funext fun i => (none ⟨_,i.property⟩).elim
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq
    (s := (univ : Finset L)) (n := 1) (by rw [card_univ]; omega)
  have pr : Proper T := ⟨card_pos.mp (by omega),fun e => by rw [e,card_univ] at ht; omega⟩
  refine ⟨s,u y₀,active,h.local_aux y₀,fun z kill => ⟨T,pr,fun _ => 0,fun _ => 0,?_⟩⟩
  intro y
  rw [contractInput,E y,kill _ (k.local_aux y),zero_mul]
end Candidate
