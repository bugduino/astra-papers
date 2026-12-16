import ResolverField

/-! Strict expression trees for list sums, products and coefficient
tables. Powers are expanded by repeated multiplication. -/
namespace Hazard.Build.Resolver
open Fast

namespace Expr
variable {K T : Type} [Field K] {b : ℕ}

def total (f : T → Expr K) : List T → Expr K
  | [] => .val 0
  | x::xs => .add (f x) (total f xs)

def product (f : T → Expr K) : List T → Expr K
  | [] => .val 1
  | x::xs => .mul (f x) (product f xs)

theorem total_eq (f : T → Expr K) (xs : List T) :
    (total f xs).eval = (xs.map (eval ∘ f)).sum := by
  induction xs <;> simp [total,eval, *]

theorem product_eq (f : T → Expr K) (xs : List T) :
    (product f xs).eval = (xs.map (eval ∘ f)).prod := by
  induction xs <;> simp [product,eval, *]

def loop (l c : ℕ) := l*(c+1)+1

theorem lengths (f : T → Expr K) (xs : List T) (c : ℕ)
    (h : ∀ i ∈ xs, (f i).size ≤ c) :
    (total f xs).size ≤ loop xs.length c ∧ (product f xs).size ≤ loop xs.length c := by
  induction xs with
  | nil => simp [total,product,size,loop]
  | cons i xs ih =>
    obtain ⟨a,b⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    have := h i (by simp)
    simp only [total,product,size,loop,List.length_cons,Nat.succ_mul] at *
    constructor <;> omega

def power (t : K) : ℕ → Expr K
  | 0 => .val 1
  | n+1 => .mul (power t n) (.val t)

theorem power_eval (t : K) (n : ℕ) :
    (power t n).eval = t^n ∧ (power t n).size = 2*n+1 := by
  induction n with
  | zero => simp [power,eval,size]
  | succ n ih =>
    simp only [power,eval,size,ih.1,ih.2,pow_succ]
    exact ⟨trivial,by omega⟩

def coeff (c : Coeffs K b) (t : K) :=
  total (fun i => .mul (.val (c i)) (power t i.val)) (List.finRange _)

theorem coeff_eq (c : Coeffs K b) (t : K) : (coeff c t).eval = Menu.value c t := by
  unfold coeff Menu.value
  have P (n : ℕ) : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [total_eq,← List.sum_toFinset _ (List.nodup_finRange _),P]
  exact Finset.sum_congr rfl fun i _ => by simp [eval,(power_eval _ _).1]

def coeffTime (b : ℕ) :=
  let d := 2*(b+1)^3+1
  loop d (2*d+3)

theorem coeff_le (c : Coeffs K b) (t : K) : (coeff c t).size ≤ coeffTime b := by
  unfold coeff coeffTime
  apply le_trans (lengths _ _ (2*(2*(b+1)^3+1)+3) ?_).1
  · rw [List.length_finRange]
  · intro i _
    simp only [size,(power_eval _ _).2]
    omega

end Expr

end Hazard.Build.Resolver
