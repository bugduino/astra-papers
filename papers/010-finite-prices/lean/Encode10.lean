import Transform10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
open Cert
variable {w : ℕ} {a b : X → ℤ}

open Finite
variable {A B U V : Type} [Fintype J] [Fintype K] [Fintype U]
  [Fintype A] [Fintype B] [Radix J] [Radix K] [Radix A] {d r : ℕ}

def embedBlock (p : U → J) (hp : Function.Injective p) (f : U → X → ℤ) (w : ℕ) :
    Vec (vec w f) w (Cert.embed p f) w := by
  let pick (z : J × Fin w) : (U × Fin w) ⊕ Fin w :=
    if h : ∃ i, p i = z.1 then .inl (h.choose,z.2) else .inr z.2
  refine ((fixed (vec w f) w 0).keep.post pick).same (fun _ => rfl) ?_
  intro x; funext z
  rcases z with ⟨j,i⟩
  by_cases h : ∃ l, p l = j
  · have hh : Cert.embed p f j x = f h.choose x := by
      conv_lhs => rw [← h.choose_spec]
      simp [Cert.embed,hp.eq_iff]
    simp only [Function.comp_apply,pick,dif_pos h,Sum.elim_inl,vec,digits,hh]
  · have hh : Cert.embed p f j x = 0 := by
      push_neg at h; simp [Cert.embed,h]
    simp only [Function.comp_apply,pick,dif_neg h,Sum.elim_inr,vec,digits,hh]

def encoded (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    (H : (Fin d → B) → ℤ) (p : U → Fin d → J) (q : V → Fin d → K)
    (hp : Function.Injective p) (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r)
    (hk : Fintype.card K ≤ r) (hr : 0 < r)
    (M : V → U → ℤ) (same : ∀ i j, kernel a b c H (q i) (p j) = M i j)
    (f : U → X → ℤ) (w : ℕ) :
    Vec (vec w f) w (fun i x => ∑ j, M i j * f j x) (w + tensorCost d r w) := by
  let G := fun l => ∑ i, ten d c l i * H i
  let g := sandwichMap a b G (Cert.embed p f)
  have he (i : V) : g (q i) = fun x => ∑ j, M i j * f j x := by
    funext x
    unfold g G
    rw [sandwich_expand]
    simp only [Cert.embed,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [mul_ite,same]
  let run := (embedBlock p hp f w).next (sandwich w a b G _ hj ha hk hr)
  refine (run.post (fun z : V × Fin w => (q z.1,z.2))).same (fun _ => rfl) ?_
  intro x; funext z
  exact congrArg (digitAt z.2.val) (congrFun (he z.1) x)

def splitDigits {g : ℕ} (hg : 0 < g) :
    (d x : ℕ) → x < g^d → Fin d → Fin g
  | 0,_,_ => Fin.elim0
  | d+1,x,h =>
    Fin.cons ⟨x%g,Nat.mod_lt _ hg⟩ (splitDigits hg d (x/g)
      ((Nat.div_lt_iff_lt_mul hg).mpr (by rw [←pow_succ]; exact h)))

lemma split_ok {g : ℕ} (hg : 0 < g) (d x : ℕ) (h : x < g^d) :
    radix g (splitDigits hg d x h) = x := by
  induction d generalizing x with
  | zero => simp at h; simp [radix,h]
  | succ d ih =>
    rw [splitDigits,radix,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,
      pow_succ,← mul_assoc,← sum_mul]
    have le : x/g < g^d := (Nat.div_lt_iff_lt_mul hg).mpr (by rw [←pow_succ]; exact h)
    change x%g + radix g (splitDigits hg d (x/g) le) * g = x
    rw [ih,mul_comm (x/g)]
    exact Nat.mod_add_div x g

def hankel {g : ℕ} (w : ℕ) (hg : 0 < g) (H : ℕ → ℤ)
    (p : U → ℕ) (q : V → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, p j < g^d) (hq : ∀ k, q k < g^d) (f : U → X → ℤ) :
    Vec (vec w f) w (fun k x => ∑ j, (multiplier g ^ d * H (q k + p j)) * f j x)
      (w + tensorCost d (2*g) w) := by
  let u := fun j => splitDigits hg d _ (hp j)
  let v := fun j => splitDigits hg d _ (hq j)
  have hinj : Function.Injective u := by
    intro i j h
    apply hi
    exact (split_ok hg d _ (hp i)).symm.trans ((congrArg (radix g) h).trans (split_ok hg d _ (hp j)))
  refine encoded (inputV g) (outputV g) (middleV g) (H ∘ radix g) u v hinj
    (by simp; omega) (by simp) (by simp; omega) (by omega) _ ?_ f w
  intro k j
  simp only [hankel_kernel,v,u,split_ok]
#print axioms hankel
end
end Astra.Build
