import Recognize

/-!
Each test uses the same fixed syntactic loops on every input. An index
pair (i,j) in the permutation matrix means vertex i received rank j.
Ranks of different vertices must differ. All unused witness bits vanish.
-/
namespace Study003.Bounded
open Uniform Representation Gates

def older (b : Bool) (x y : Term) : Form :=
  .or (arc x y) (.and (tag b x) (tag (!b) y))

def leafEdge (b : Bool) (x y : Term) : Form :=
  .and (.lt (.lit 0) y)
    (.or (.and (.eq x (.lit 0)) (tag b (.sub y (.lit 1))))
      (.and (.lt (.lit 0) x) (arc (.sub x (.lit 1)) (.sub y (.lit 1)))))

def perm (span : Span) (size : Term) (r : Term → Term → Form) : Form :=
  let entry (i j : Term) := Form.bit .witness (.add j (.mul size i))
  .and (.all .bits (.or (.lt (.reg 0) (.mul size size)) (.neg (.bit .witness (.reg 0)))))
    (.and (.all span (.ex span (entry (.reg 1) (.reg 0))))
      (.all span (.all span (.all span (.all span
        (.imp (entry (.reg 3) (.reg 2)) (.imp (entry (.reg 1) (.reg 0))
          (.and (.iffB (.eq (.reg 3) (.reg 1)) (.eq (.reg 2) (.reg 0)))
            (.imp (r (.reg 3) (.reg 1)) (.lt (.reg 2) (.reg 0)))))))))))

def test : Test → Bool → Form
  | .leaf,b => perm .extra (.add .dim (.lit 1)) (leafEdge b)
  | .order,b => perm .base .dim (older b)

variable {n : ℕ} (xs : List Bool) (w : Env (width xs.length)) (v : List Bool)

def state (n : ℕ) := Data.mk xs (List.ofFn w) v n

theorem index_read (l : ℕ) (w : Env l) (i j : Fin n) :
    (List.ofFn w)[j.val+n*i.val]?.getD false = MatrixTest.take n w (i,j) := by
  simp only [MatrixTest.take,List.getElem?_ofFn]
  split <;> rfl

theorem perm_iff (d : Data) (hd : d.xs = xs) (hw : d.cert = List.ofFn w)
    (a : Span) (m : Term) (r : Term → Term → Form) (R : Fin n → Fin n → Bool)
    (ha : a.size d = n) (hm : ∀ s, m.read d s = n)
    (hr : ∀ (i j k l : Fin n), Holds d [l.val,k.val,j.val,i.val] (r (.reg 3) (.reg 1)) ↔
      R i k = true) :
    Holds d [] (perm a m r) ↔ MatrixTest.accept R w = true := by
  have hb : Span.size d .bits = width xs.length := by simp [Span.size,hd]
  simp only [perm,hand,hall,hex,hor,hlt,hneg,hbit,ha,hb,Bank.bits,hw,
    Term.read,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,hm,
    MatrixTest.accept,Bool.and_eq_true,MatrixTest.clean_iff,MatrixTest.check_iff]
  rw [hb,ha]
  apply and_congr
  · apply forall_congr'
    intro i
    rw [List.getElem?_ofFn,dif_pos i.isLt]
    simp [or_iff_not_imp_left]
  apply and_congr
  · simp only [index_read]
  · simp only [himp,hand,hiff,heq,hr,hlt,hbit,Bank.bits,hw,Term.read,hm,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      Prod.forall,index_read,← Fin.ext_iff]
    rfl

theorem test_order (b : Bool) :
    Holds (state xs w v n) [] (test .order b) ↔
      MatrixTest.accept (before (n:=n) xs b) w = true := by
  apply perm_iff xs w _ rfl rfl _ _ _ _ rfl (fun _ => rfl)
  intro i j k l
  cases b <;> simp [older,arc,tag,Term.read,Bank.bits,state,before,edge,marked]

theorem test_leaf (b : Bool) :
    Holds (state xs w v n) [] (test .leaf b) ↔
      MatrixTest.accept (below (n:=n) xs b) w = true := by
  apply perm_iff xs w _ rfl rfl _ _ _ _ rfl (fun _ => rfl)
  rintro ⟨_|i,hi⟩ j ⟨_|k,hk⟩ l <;> cases b <;>
    simp [leafEdge,arc,tag,Term.read,Bank.bits,state,below,edge,marked,Fin.succ]

theorem test_ok (t : Test) (b : Bool) :
    Holds (state xs w v (orderSize xs)) [] (test t b) ↔ verify xs t b w = true := by
  cases t
  · exact test_leaf xs w v _
  · exact test_order xs w v _

def blank : Form := .all .bits (.neg (.bit .witness (.reg 0)))

theorem blank_ok (d : Data) (hd : d.xs = xs) (hw : d.cert = List.ofFn w) :
    Holds d [] blank ↔ ∀ i, w i = false := by
  have hb : Span.size d .bits = width xs.length := by simp [Span.size,hd]
  rw [blank,hall]
  simp only [hneg,hbit,Term.read,Bank.bits,hw,List.getElem?_cons_zero,Option.getD_some]
  rw [hb]
  apply forall_congr'
  intro i
  rw [List.getElem?_ofFn,dif_pos i.isLt]
  simp

/-- The extra accepting witness on a malformed string belongs to the
negative counter alone. -/
def verdict (t : Test) (side : Bool) :=
  let yes := Form.and header (test t (Language.endpoint t side))
  if side then yes else Form.or yes (.and (.neg header) blank)

def machine (t : Test) (side : Bool) := script (verdict t side)

def run (xs : List Bool) (t : Test) (side : Bool) (w : Env (width xs.length)) :=
  (machine t side).execute xs (List.ofFn w)

theorem agree (t : Test) (side : Bool) :
    (run xs t side w).value = Language.check xs t side w := by
  let a := verdict t side
  let d := (script a).finalData xs (List.ofFn w)
  have h : Holds d [] header ↔ Domain.accepts xs = true := header_ok _ _ _
  have g : Holds d [] (test t (Language.endpoint t side)) ↔
      (Uniform.run xs t (Language.endpoint t side) w).value = true := by
    rw [Uniform.run_eq]
    exact test_ok xs w d.aux _ _
  have b : Holds d [] blank ↔ ∀ i, w i = false := blank_ok xs w d rfl rfl
  apply Bool.eq_iff_iff.mpr
  rw [run,Code.result]
  change Holds d [] (verdict t side) ↔ _
  generalize he : Domain.accepts xs = ok at h
  unfold Language.check
  rw [he]
  cases ok <;> cases side <;> simp only [verdict,if_true,if_false,Bool.false_eq_true,
    hand,hor,hneg,h,g,b,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,
    decide_eq_true_iff] <;> tauto

theorem counted (t : Test) (side : Bool) :
    Fintype.card {u : Env (width xs.length) // (run xs t side u).value = true} =
      Language.total xs t side := by
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv (fun u => by rw [agree]; rfl)

theorem full_test (t : Test) (m : Language.Mode) :
    (∀ b, Tape.Poly (machine t b).budget) ∧
    (∀ (ys : List Bool) b (u : Env (width ys.length)),
      (run ys t b u).cost ≤ (machine t b).budget ys.length) ∧
    ∀ ys, Language.yes t m ys ↔ Language.compare m
      (Fintype.card {u : Env (width ys.length) // (run ys t true u).value = true})
      (Fintype.card {u : Env (width ys.length) // (run ys t false u).value = true}) := by
  refine ⟨fun _ => Code.polynomial _,fun ys b u =>
    Code.clock _ _ _ (List.length_ofFn),fun ys => ?_⟩
  rw [counted,counted]
  exact Language.all_strings ys t m

#print axioms machine
#print axioms agree
#print axioms full_test

structure CoinCode where
  positive : Code
  negative : Code

def CoinCode.play (c : CoinCode) (xs : List Bool) : List Bool → Run
  | [] => ⟨false,1⟩
  | true::us =>
    let z := c.positive.execute xs us
    ⟨z.value,z.cost+2⟩
  | false::us =>
    let z := c.negative.execute xs us
    ⟨!z.value,z.cost+2⟩

def CoinCode.bound (c : CoinCode) (l : ℕ) :=
  c.positive.budget l + c.negative.budget l + 2

def coinsFor (t : Test) : CoinCode := ⟨machine t true,machine t false⟩

theorem CoinCode.time (c : CoinCode) : Tape.Poly c.bound ∧
    ∀ x u : List Bool, u.length = Language.coins x.length →
      (c.play x u).cost ≤ c.bound x.length := by
  refine ⟨(c.positive.polynomial.add c.negative.polynomial).add (.const 2),?_⟩
  intro x u hu
  cases u with
  | nil => simp [Language.coins] at hu
  | cons b u =>
    have h := Nat.succ.inj hu
    cases b
    · exact Nat.add_le_add_right ((c.negative.clock x u h).trans (Nat.le_add_left _ _)) 2
    · exact Nat.add_le_add_right ((c.positive.clock x u h).trans (Nat.le_add_right _ _)) 2

theorem coins_eq (t : Test) (u : Env (Language.coins xs.length)) :
    ((coinsFor t).play xs (List.ofFn u)).value = Language.trial t xs u := by
  unfold Language.trial Language.join
  rw [List.ofFn_succ]
  cases hb : u (0 : Fin (width xs.length+1))
  · exact congrArg Bool.not (agree xs (Fin.tail u) t false)
  · exact agree xs (Fin.tail u) t true

/-- A fixed finite program for each poset question, polynomially many
coins and polynomially many operations of the bounded language.
Equality is exact, with no rounding of the number of random bits. -/
theorem threshold (t : Test) (m : Language.Mode) :
    Tape.Poly Language.coins ∧ Tape.Poly (coinsFor t).bound ∧
    (∀ x u : List Bool, u.length = Language.coins x.length →
      ((coinsFor t).play x u).cost ≤ (coinsFor t).bound x.length) ∧
    ∀ x, Language.yes t m x ↔ Language.compare m
      (2*Fintype.card {u : Env (Language.coins x.length) //
        ((coinsFor t).play x (List.ofFn u)).value = true}) (2^Language.coins x.length) := by
  refine ⟨Language.poly_coins,(coinsFor t).time.1,(coinsFor t).time.2,fun x => ?_⟩
  have he : Fintype.card {u : Env (Language.coins x.length) //
      ((coinsFor t).play x (List.ofFn u)).value = true} = Language.votes t x := by
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun _ => by rw [coins_eq]; rfl)
  rw [he]
  exact Language.majority t m x

#print axioms coins_eq
#print axioms threshold

end Study003.Bounded
