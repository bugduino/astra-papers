import BinaryMembership

/-! Two strict relations given separately, with the same vertex count.
Their row-major matrices follow a single unary header. No shared
suborder, leaf labels or marked vertices are needed by the verifier. -/
namespace Study003.Paired
open Bounded Representation Uniform Gates Orders Language
open scoped Classical
variable {n : ℕ}

def amount (n : ℕ) := n+1+(n*n+n*n)
def cell (xs : List Bool) (b : Bool) (i j : Fin n) :=
  xs[n+1+((if b then n*n else 0)+(j.val+n*i.val))]?.getD false

def rel (xs : List Bool) (b : Bool) (i j : Fin (orderSize xs)) := cell xs b i j = true

def legal (xs : List Bool) :=
  xs.length = amount (orderSize xs) ∧
  ∀ b, Irreflexive (rel xs b) ∧ Transitive (rel xs b)

def yes (m : Mode) (xs : List Bool) :=
  legal xs ∧ Language.compare m (extensions (rel xs true)) (extensions (rel xs false))

def arcAt (b : Bool) (x y : Term) : Form :=
  .bit .input (.add (.add .dim (.lit 1))
    (.add (if b then .mul .dim .dim else .lit 0) (.add y (.mul .dim x))))

def strict (b : Bool) : Form :=
  .and (.all .base (.neg (arcAt b (.reg 0) (.reg 0))))
    (.all .base (.all .base (.all .base
      (.imp (arcAt b (.reg 2) (.reg 1)) (.imp (arcAt b (.reg 1) (.reg 0))
        (arcAt b (.reg 2) (.reg 0)))))))

def valid : Form :=
  .and (.eq .len (.add (.add .dim (.lit 1)) (.add (.mul .dim .dim) (.mul .dim .dim))))
    (.and (strict false) (strict true))

variable (xs : List Bool) (w : Env (width xs.length)) (v : List Bool)

theorem strict_ok (b : Bool) :
    Holds (state xs w v (orderSize xs)) [] (strict b) ↔
      Irreflexive (rel xs b) ∧ Transitive (rel xs b) := by
  cases b <;> simp [strict,arcAt,Term.read,Bank.bits,state,Span.size,rel,cell,
    Irreflexive,Transitive]

theorem valid_ok : Holds (state xs w v (orderSize xs)) [] valid ↔ legal xs := by
  rw [valid,hand,hand,strict_ok,strict_ok,legal,Bool.forall_bool]
  simp [amount,state,Term.read]

theorem perm_ok (b : Bool) :
    Holds (state xs w v (orderSize xs)) [] (perm .base .dim (arcAt b)) ↔
    MatrixTest.accept (cell (n:=orderSize xs) xs b) w = true := by
  apply perm_iff xs w _ rfl rfl _ _ _ _ rfl (fun _ => rfl)
  intro i j k l
  cases b <;> simp [arcAt,Term.read,Bank.bits,state,cell]

def program (b : Bool) :=
  let check := Form.and valid (perm .base .dim (arcAt b))
  script (if b then check else Form.or check (.and (.neg valid) blank))

def check (b : Bool) (w : Env (width xs.length)) :=
  ((program b).execute xs (List.ofFn w)).value

theorem iff_check (b : Bool) :
    check xs b w = true ↔
      (legal xs ∧ MatrixTest.accept (cell (n:=orderSize xs) xs b) w = true) ∨
      (b = false ∧ ¬legal xs ∧ ∀ i, w i = false) := by
  let d := (program b).finalData xs (List.ofFn w)
  have h : Holds d [] valid ↔ legal xs := valid_ok xs w d.aux
  have g : Holds d [] (perm .base .dim (arcAt b)) ↔
      MatrixTest.accept (cell (n:=orderSize xs) xs b) w = true := perm_ok xs w d.aux b
  have u : Holds d [] blank ↔ ∀ i, w i = false := blank_ok xs w d rfl rfl
  rw [check,Code.result]
  change Holds d [] (if b then _ else _) ↔ _
  cases b <;> simp only [if_true,if_false,Bool.false_eq_true,hand,hor,hneg,h,g,u] <;> tauto

noncomputable def tally (b : Bool) :=
  Fintype.card {w : Env (width xs.length) // check xs b w = true}

theorem exact_count (b : Bool) (h : legal xs) :
    tally xs b = extensions (rel xs b) := by
  have sz : orderSize xs ≤ xs.length+1 := (orderSize_le _).trans (Nat.le_succ _)
  have eq : tally xs b =
      Fintype.card {w : Env (width xs.length) //
        MatrixTest.accept (cell (n:=orderSize xs) xs b) w = true} := by
    apply Fintype.card_congr
    apply (Equiv.refl _).subtypeEquiv
    intro w
    simp [iff_check,h]
  rw [eq,extensions,Fintype.card_fin]
  exact MatrixTest.count (cell (n:=orderSize xs) xs b) (Nat.mul_le_mul sz sz)

theorem invalid (h : ¬legal xs) : tally xs true = 0 ∧ tally xs false = 1 := by
  constructor
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun z => by simpa [iff_check,h] using z.property⟩
  · apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨fun _ => false, by simp [iff_check,h]⟩,fun z => ?_⟩
    exact Subtype.ext (funext fun i => ((iff_check xs _ false).mp z.property |>.resolve_left
      (fun p => h p.1)).2.2 i)

def experiment : CoinCode := ⟨program true,program false⟩

theorem experiment_eq (u : Env (coins xs.length)) :
    (experiment.play xs (List.ofFn u)).value = Language.join (check xs) u := by
  unfold Language.join
  rw [List.ofFn_succ]
  cases hb : u (0 : Fin (width xs.length+1)) <;> rfl

noncomputable def votes :=
  Fintype.card {u : Env (coins xs.length) // (experiment.play xs (List.ofFn u)).value = true}

theorem split :
    votes xs = tally xs true + (2^width xs.length - tally xs false) ∧
    tally xs false ≤ 2^width xs.length := by
  have he : Fintype.card (Env (width xs.length)) = 2^width xs.length := by
    unfold Env
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have bal : votes xs = Fintype.card {u : Env (width xs.length + 1) //
      Language.join (check xs) u = true} := by
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun u => by rw [experiment_eq];rfl)
  rw [bal,halves,Fintype.card_subtype_compl,he]
  exact ⟨rfl,(Fintype.card_subtype_le (fun w => check xs false w = true)).trans he.le⟩

theorem threshold (m : Mode) : yes m xs ↔
    Language.compare m (2*votes xs) (2^coins xs.length) := by
  obtain ⟨v,l⟩ := split xs
  rw [coins,pow_succ]
  by_cases h : legal xs
  · rw [yes,and_iff_right h,← exact_count xs true h,← exact_count xs false h]
    cases m <;> simp only [Language.compare] <;> omega
  · have H := invalid xs h
    obtain ⟨p,q⟩ := H
    constructor
    · exact fun g => (h g.1).elim
    · intro k
      exfalso
      cases m <;> simp only [Language.compare] at k <;> omega

open Tape Stacks

theorem verifier :
    ∃ (s : ℕ) (b : Machine s) (c : ℕ → ℕ), Poly c ∧
      ∀ (input : List Bool) (x : Env (coins input.length)),
        accepts b (c input.length) (load input (coins input.length)) x ↔
          (experiment.play input (List.ofFn x)).value = true := by
  obtain ⟨p,t,ht,h⟩ := Stacks.reversed experiment
  apply Feed.compile (Feed.Reader.machine p) coins _
    (Feed.Reader.duration_poly (substPoly ht (Poly.id.add poly_coins)))
    (fun s u => (experiment.play s (List.ofFn u)).value)
  intro input x
  obtain ⟨r,lim,ok⟩ := h input (List.ofFn x)
  rw [List.length_ofFn] at lim
  refine ⟨_,?_,Feed.Reader.load List.length_ofFn ok⟩
  dsimp only [Feed.Reader.duration]
  gcongr

theorem membership (m : Mode) : balanced m (yes m) := by
  obtain ⟨s,b,c,hc,h⟩ := verifier
  let p : Family := ⟨s,b,coins,c,poly_coins,hc⟩
  refine ⟨p,fun l => Nat.succ_pos _,fun u => ?_⟩
  have E : p.accepted u = votes u := by
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (h u)
  rw [E]
  exact threshold _ m

#print axioms membership

end Study003.Paired
