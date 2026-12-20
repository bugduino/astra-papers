import WideCover
import WalkTail
namespace Astra.Moment
noncomputable section
open Classical Finset Real Module Walk
open scoped RealInnerProductSpace
variable {X J L U P : Type} [Fintype L] [Nonempty L] [DecidableEq L]
    [Fintype X] [Fintype U] [Fintype P] [Nonempty X] [Nonempty U] [Nonempty P]
    {d R t z m p r j : ℕ}

def sampled (y : Fin m → Fin d → L) (R t : ℕ) :=
  ∀ C : L → Op (Vec R), (∀ l, C l ∈ Ball (Vec R)) →
    2*(univ.filter fun i => overlook C (y i)).card ≤ t*R

def tuples (G : Net X P) (e : X ≃ (Fin d → L) × U)
    (x : Walk.Path X P m) (i : Fin m) := (e (site G i.castSucc x)).1

def pull (e : X ≃ (Fin d → L) × U) (s : Finset (Fin d → L)) :=
  univ.filter fun x => (e x).1 ∈ s
lemma pull_mass (e : X ≃ (Fin d → L) × U) (s : Finset (Fin d → L)) :
    av (flag (pull e s)) = av (flag s) := by
  let f (z : (Fin d → L) × U) := flag s z.1
  have he := change e f
  rw [prod f] at he
  have eq : flag (pull e s) = fun x => f (e x) := by funext x; simp [f,pull,flag]
  rw [eq,he]
  apply congrArg av; funext i; exact Walk.const (I:=U) (flag s i)

theorem tuple_tail (G : Net X P) (gap : Gap G (1/2^80))
    (e : X ≃ (Fin d → L) × U)
    (hr : 0 < R) (large : 1024*p ≤ d) (hj : p = 2^j) (rare : 2^160*R ≤ 16^p)
    (len : m ≤ 2^140*z) (test : 4*z ≤ t*R)
    (entropy : 7*(Fintype.card L*(R*R)) + r ≤ z) :
    2^r * (univ.filter fun x : Walk.Path X P m => ¬ sampled (tuples G e x) R t).card ≤
      Fintype.card (Walk.Path X P m) := by
  obtain ⟨S,hs,thin,covers⟩ := net_tests L hr large hj
  let Bad := fun s => univ.filter (fun x : Walk.Path X P m => 2*z ≤ countAt G (pull e s) x)
  have he (s) (mem : s ∈ S) : 2^z * (Bad s).card ≤ Fintype.card (Walk.Path X P m) := by
    refine walk_tail gap ?_ len
    rw [pull_mass,mass,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have up := (Nat.mul_le_mul_right s.card rare).trans (thin s mem)
    rw [mul_comm (2^160) R,mul_assoc] at up
    have low := Nat.le_of_mul_le_mul_left up hr
    rw [mul_comm]
    exact_mod_cast low
  have all : (univ.filter fun x : Walk.Path X P m => ¬sampled (tuples G e x) R t) ⊆ S.biUnion Bad := by
    intro x hx
    have no := (mem_filter.mp hx).2
    unfold sampled at no
    push_neg at no
    obtain ⟨C,norm,ex⟩ := no
    obtain ⟨s,mem,det⟩ := covers C norm
    refine mem_biUnion.mpr ⟨s,mem,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    refine le_trans ?_ (card_le_card (show (univ.filter fun i => overlook C (tuples G e x i)) ⊆
      univ.filter fun i : Fin m => site G i.castSucc x ∈ pull e s from ?_))
    · omega
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,det _ (mem_filter.mp hi).2⟩⟩
  have hc : S.card*2^r ≤ 2^z := by
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    have h := Nat.pow_le_pow_left (by decide : 65 ≤ 2^7) (Fintype.card L*(R*R))
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by decide) entropy
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^z by positivity)
  have up : 2^z * (S.biUnion Bad).card ≤ S.card*Fintype.card (Walk.Path X P m) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa using sum_le_sum he
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (card_le_card all)).trans up)).trans ?_
  rw [← mul_assoc,mul_comm (2^r)]
  exact Nat.mul_le_mul_right _ hc
#print axioms tuple_tail
end
end Astra.Moment
