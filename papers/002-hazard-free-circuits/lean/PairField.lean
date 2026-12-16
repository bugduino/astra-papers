import PairDistinct
import PairDivide

/-! A realized field. Data and operations use the concrete coefficient
vectors, never the quotient equivalence used to prove the field laws. -/
namespace Hazard.Machine
open Cell Build Build.BinaryField
variable {I J : Type} {t : Task I} {s : Task J} {d n : I → ℕ}
    {x y : ∀ i, BinaryField.Word (d i)}

def elem {m : Modulus} (a : Elem m) := bits a.raw
variable {m : I → Modulus} {a b : ∀ i, Elem (m i)}

theorem FieldData.equal (h : FieldData t m) : Checks t (fun i => elem (m:=m i)) := by
  intro J r z a b u v
  have E := Checks.vector (e:=fun _ => bitCell) Checks.bit h.words.dim.succ z
    (fun j => (a j).raw) (fun j => (b j).raw) u v
  apply E.cast
  intro j
  apply congrArg Cell.flag
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases a j
  cases b j
  simp

theorem FieldData.zero (h : FieldData t m) :
    Runs t (fun i => elem (0 : Elem (m i))) := h.words.zero

theorem FieldData.one (h : FieldData t m) :
    Runs t (fun i => elem (1 : Elem (m i))) := h.words.unit

theorem FieldData.add (h : FieldData t m)
    (u : Runs t (fun i => elem (a i))) (v : Runs t (fun i => elem (b i))) :
    Runs t (fun i => elem (a i+b i)) :=
  h.words.plus (x:=fun i => (a i).raw) (y:=fun i => (b i).raw) h.modulus u v

theorem FieldData.mul (h : FieldData t m)
    (u : Runs t (fun i => elem (a i))) (v : Runs t (fun i => elem (b i))) :
    Runs t (fun i => elem (a i*b i)) :=
  h.words.times (x:=fun i => (a i).raw) (y:=fun i => (b i).raw) h.modulus u v

theorem FieldData.sub (h : FieldData t m)
    (u : Runs t (fun i => elem (a i))) (v : Runs t (fun i => elem (b i))) :
    Runs t (fun i => elem (a i-b i)) := by
  simp only [sub_eq_add_neg]
  exact h.add (a:=a) (b:=fun i => -b i) u v

theorem FieldData.inv (h : FieldData t m) (u : Runs t (fun i => elem (a i))) :
    Runs t (fun i => elem (a i)⁻¹) :=
  h.words.inv (x:=fun i => (a i).raw) h.modulus u

theorem FieldData.pow (h : FieldData t m) (u : Runs t (fun i => elem (a i))) (v : Count t n) :
    Runs t (fun i => elem (a i^n i)) := by
  apply Runs.repeat n (fun i j => elem (a i ^ j)) v.read v.bound (h.one.cast (by simp))
  intro J s z k _ _ q
  exact ((h.pull z).mul (a:=fun j => a (z j)^k j) (b:=fun j => a (z j)) q (u.pull z)).cast
    (fun _ => congrArg elem (pow_succ _ _).symm)

theorem FieldData.entries (h : FieldData t m) :
    Runs t (fun i => series elem (Elem.entries (m i))) := by
  apply Checks.dedup (e:=fun _ => elem) (xs:=fun i =>
    (BinaryField.list (m i).d).map (Elem.wrap (m i))) h.equal _ (by simpa using h.words.len)
  have E := Runs.mapList (fun i w => elem (Elem.wrap (m i) w)) h.words.words h.words.len
  have step {J : Type} {s : Task J} (a : Access s t)
      (w : ∀ j, BinaryField.Word (m (a j)).d)
      (_ : ∀ j, w j ∈ BinaryField.list (m (a j)).d) (u : Runs s (fun j => bits (w j))) :
      Runs s (fun j => elem (Elem.wrap (m (a j)) (w j))) := by
    have H := (u.lastBit (h.words.dim.pull a)).bitZero
    apply (Runs.cond H u (h.zero.pull a)).cast
    intro j
    simp only [Elem.wrap,decide_eq_true_eq]
    split <;> rfl
  exact (E step).cast fun _ => by simp [series,Function.comp_def]

theorem FieldData.len (h : FieldData t m) : Fits t (fun i => (Elem.entries (m i)).length) :=
  h.words.len.mono fun _ => (List.dedup_sublist _).length_le.trans (List.length_map _).le

#print axioms FieldData.entries
#print axioms FieldData.inv

end Hazard.Machine
