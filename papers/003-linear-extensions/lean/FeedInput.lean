import FeedTape

/-! No endmarker after the witness. The invariant tracks all remaining
bits, including blank symbols that belong to the instance or witness. -/
namespace Study003.Feed
open Blocks Sweep Tape Gates
variable {k : ℕ}

def input (xs ys : List Bool) := List.replicate xs.length true ++ false :: (xs ++ ys)

theorem load_eq {w : ℕ} (xs : List Bool) (x : Env w) (i : ℕ) :
    Sum.elim id x (load xs w i) = (input xs (List.ofFn x))[i]?.getD false := by
  by_cases hn : i ≤ xs.length
  · rw [load_prefix _ _ _ hn]
    unfold input
    rcases hn.eq_or_lt with rfl|h
    · simp
    · rw [List.getElem?_append_left (by simpa)]
      simp [List.getElem?_replicate,h]
  · have H : xs.length < i := by omega
    let j := i-(xs.length+1)
    have hi : i = xs.length+1+j := by unfold j; omega
    rw [hi]
    have E (l r : List Bool) (m : ℕ) : (l++r)[l.length+m]? = r[m]? := by
      simp [List.getElem?_append_right]
    unfold input
    rw [show xs.length+1+j = (List.replicate xs.length true).length + (j+1) by simp; omega,
      E,List.getElem?_cons_succ,List.length_replicate]
    by_cases hj : j < xs.length
    · rw [show xs.length+(j+1) = xs.length+1+j by omega,load_input xs w ⟨j,hj⟩,
        List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
      rfl
    · rw [List.getElem?_append_right (by omega),List.getElem?_ofFn]
      simp only [load,Int.natCast_nonneg,not_false_eq_true,Int.toNat_natCast]
      rw [if_neg (by omega)]
      simp only [show xs.length+(j+1)-(xs.length+1) = j by omega,
        dif_neg hj,if_neg (show ¬xs.length+(j+1) ≤ xs.length by omega)]
      split <;> rfl

def chunks (k : ℕ) (xs : List Bool) : List (Letter k) :=
  List.ofFn fun i : Fin (xs.length+1) => fun f : Fin k => xs[i.val*k+f.val]?.getD false

def Packed (j : Fin k) (ls : List (Letter k)) (xs : List Bool) :=
  ∀ n : ℕ, ∀ f : Fin k, ∀ t : ℕ, n*k+f.val = j.val+t → t < xs.length →
    ∃ a, ls[n]? = some a ∧ xs[t]? = some (a f)

theorem start_packed (hk : 0 < k) (xs : List Bool) :
    Packed ⟨0,hk⟩ (chunks k xs) xs := by
  intro n f t h ht
  change n*k+f.val = 0+t at h
  have hn := Nat.le_mul_of_pos_right n hk
  have e : n*k+f.val = t := by omega
  simp only [chunks,List.getElem?_ofFn,dif_pos (show n < xs.length+1 by omega),e,
    List.getElem?_eq_getElem ht,Option.getD_some]
  refine ⟨_,rfl,?_⟩
  simp only [e,List.getElem?_eq_getElem ht,Option.getD_some]

theorem peel {xs : List Bool} {ls : List (Letter k)} {j : Fin k} {b : Bool}
    (h : Packed j ls (b::xs)) :
    ∃ a r, ls = a::r ∧ b = a j ∧
      (∀ h : j.val+1 < k, Packed ⟨j.val+1,h⟩ (a::r) xs) ∧
      (j.val+1 = k → Packed ⟨0,by have := j.isLt; omega⟩ r xs) := by
  obtain ⟨a,ha,hb⟩ := h 0 j 0 (by simp) (by simp)
  cases ls with
  | nil => contradiction
  | cons c r =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at ha hb
    subst c
    refine ⟨a,r,rfl,hb,?_,?_⟩
    · intro hj n f t e ht
      change n*k+f.val = j.val+1+t at e
      exact h n f (t+1) (by omega) (by simpa)
    · intro hj n f t e ht
      change n*k+f.val = 0+t at e
      exact h (n+1) f (t+1) (by rw [Nat.succ_mul]; omega) (by simpa)

theorem chunk_at (hk : 0 < k) (xs : List Bool) (n : ℕ) (f : Fin k) :
    (chunks k xs)[n]?.getD zero f = xs[n*k+f.val]?.getD false := by
  simp only [chunks,List.getElem?_ofFn]
  split
  · rfl
  · have := Nat.le_mul_of_pos_right n hk
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem inward {Q : Type} {w : ℕ} (m : Device Q k) (hk : 0 < k)
    (xs : List Bool) (x : Env w) (q : Q)
    (h : ∀ a, m.act m.start a = (q,a,.right)) :
    step m (mirror (init (reflect m) (load xs w) x)) =
      spot q (chunks k (input xs (List.ofFn x))) [] := by
  simp only [step,mirror,init,show (reflect m).start = m.start from rfl,h,Dir.z]
  congr 1
  funext i f
  cases i with
  | negSucc n =>
    change _ =
      (chunks k (input xs (List.ofFn x)))[n]?.getD zero f
    rw [chunk_at hk]
    have e : -(Int.negSucc n + 1) = (n:ℤ) := by omega
    rw [e]
    have z : ((n:ℤ)*k+f.val) = (↑(n*k+f.val) : ℤ) := by simp
    split
    · next hn =>
      have : n = 0 := by omega
      subst n
      simp only [Blocks.pack,neg_zero,zero_mul,zero_add,load_eq]
    · simp only [Blocks.pack,z,load_eq]
  | ofNat n =>
    rw [if_neg (by change (n:ℤ)+1 ≠ 0; omega)]
    have E : -(Int.ofNat n + 1)*(k:ℤ) + f.val < 0 := by
      change -((n:ℤ)+1)*k+f.val < 0
      have hb : (k:ℤ) ≤ ((n:ℤ)+1)*k := by
        rw [add_mul,one_mul]; exact le_add_of_nonneg_left (by positivity)
      rw [neg_mul]; omega
    simp only [Blocks.pack,Tape.load,if_pos E]
    rfl

end Study003.Feed
