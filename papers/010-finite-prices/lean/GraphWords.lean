import CheckGroups
import Mathlib.Data.Nat.Bitwise
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I P D : Type} [Fintype I] [Fintype P] [Fintype D]
    {B d h H : ℕ}

def labels (p : (I → Bool) → P → Bool) (x : I → Bool) := Sum.elim x (p x)
def graph (p : (I → Bool) → P → Bool) : Finset (V (I ⊕ P)) :=
  univ.image fun x => word (labels p x)

lemma graph_binary (p : (I → Bool) → P → Bool) : Binary (graph p) := by
  intro v hv i
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  unfold word
  split <;> simp

structure Data (I P D : Type) [Fintype I] (H : ℕ) where
  rows : D → V I
  integer : ∀ i, Integral (rows i)
  bound : ∀ i j, |rows i j| ≤ H
  report : (I → Bool) → P → Bool
  agrees : ∀ x y, report x = report y → ∀ i, form (word x) (rows i) = form (word y) (rows i)

variable (s : Data I P D H)
def Data.plan (B d : ℕ) : Scheme I (I ⊕ P) D (P → Bool) where
  ix := Sum.inl
  inj := Sum.inl_injective
  report := s.report
  H := s.rows
  integral := s.integer
  pin := lockPrice Sum.inr id (lockSize (I ⊕ P) D H (grid B) d)

lemma Data.encoder (B d : ℕ) :
    Encoding (s.plan B d) (graph s.report) Sum.inr id := by
  constructor
  · intro y
    exact ⟨_,mem_image.mpr ⟨y,mem_univ _,rfl⟩,rfl,rfl⟩
  intro y u hu eq
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  exact s.agrees _ _ (word_inj (show word (s.report x) = word (s.report y) from eq))

lemma Data.test (far : Apart (nullspace s.rows) h) (size : h ≤ Fintype.card I)
    (steps : d ≤ B) :
    Test (s.plan B d) (graph s.report) B d h :=
  make_test (graph_binary _) (s.encoder B d) s.bound rfl far size steps

def pack (w : ℕ) (n : ℕ) (i : Fin w) := n.testBit i
lemma pack_inj {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) (eq : pack w x = pack w y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact congrFun eq ⟨i,hi⟩
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt (hx.trans_le le),Nat.testBit_eq_false_of_lt (hy.trans_le le)]

def natReport (A : D → I → ℕ) (w : ℕ) (y : I → Bool) (j : D × Fin w) :=
  pack w (∑ i, if y i then A j.1 i else 0) j.2

def natData (A : D → I → ℕ) (w : ℕ) (bound : ∀ j i, A j i ≤ H)
    (fit : ∀ j, ∑ i, A j i < 2^w) : Data I (D × Fin w) D H where
  rows j i := A j i
  integer _ _ := ⟨_,by rw [Int.cast_natCast]⟩
  bound j i := by rw [Nat.abs_cast]; exact_mod_cast bound j i
  report := natReport A w
  agrees x y e j := by
    have cap (u : I → Bool) : (∑ i, if u i then A j i else 0) < 2^w :=
      lt_of_le_of_lt (sum_le_sum (fun i _ => by split <;> simp)) (fit j)
    have h := pack_inj (cap x) (cap y) (funext fun i => congrFun e (j,i))
    have hh := congrArg (Nat.cast : ℕ → ℝ) h
    simpa only [form,word,ite_mul,one_mul,zero_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using hh

def groupData (G : Groups I D) (size : ∀ j, (G j).card ≤ 16384) :
    Data I (D × Fin 15) D 1 where
  rows := groupRow G
  integer := group_integer G
  bound := by intro i j; unfold groupRow; split <;> norm_num
  report x j := pack 15 (sumBits G x j.1) j.2
  agrees x y e j := by
    have cap (v) : sumBits G v j < 2^15 :=
      (card_filter_le _ _).trans_lt ((size j).trans_lt (by decide))
    rw [group_total,group_total,pack_inj (cap x) (cap y) (funext fun i => congrFun e (j,i))]

def combineData {Q E : Type} {H' : ℕ} (x : Data I P D H) (y : Data I Q E H') :
    Data I (P ⊕ Q) (D ⊕ E) (max H H') where
  rows := Sum.elim x.rows y.rows
  integer j := by cases j with
    | inl i => exact x.integer i
    | inr i => exact y.integer i
  bound j i := by cases j with
    | inl v => exact le_trans (x.bound v i) (Nat.cast_le.mpr (le_max_left _ _))
    | inr v => exact le_trans (y.bound v i) (Nat.cast_le.mpr (le_max_right _ _))
  report u := Sum.elim (x.report u) (y.report u)
  agrees u v e i := by cases i with
    | inl j => exact x.agrees u v (funext fun a => congrFun e (.inl a)) j
    | inr j => exact y.agrees u v (funext fun a => congrFun e (.inr a)) j

end
end Astra.Finite
