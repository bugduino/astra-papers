import RowCost
namespace Iso
noncomputable section

variable {X I : Type} [DecidableEq I] [Fintype I] {A : Bank X} {r : ℕ}

namespace Ret
local notation "d" => Fintype.card I

theorem solve_net (rows : X → Fin r → Row I)
    (h : ∀ j, visible A (fun x => rows x j)) :
    Net A (r * stepCost d) (bank fun x => solve (rows x)) := by
  induction r with
  | zero =>
    rw [zero_mul]
    apply Net.route
    rintro f (he|⟨ij,he⟩)
    · exact .inr ⟨true,he⟩
    · exact .inr ⟨coeff ((initial I).col ij.1) ij.2,he⟩
  | succ r ih =>
    let tail := fun x j => rows x (Fin.succ (n:=r) j)
    have h₀ := (ih tail (fun j => h j.succ)).keep
    rw [add_mul,one_mul]
    exact h₀.link (step_net (fun x => solve (tail x)) (fun x => rows x 0)
      (feeds.left _ _) (fun j => (h 0 j).pre (feeds.right _ _)))

def lastCost (n : ℕ) := n*(n*(evalCost n+evalCost n+1+1)+1)+1
theorem unique_sig (M : X → Ret I) (h : avail A M) :
    Sig A (lastCost d) (fun x => (M x).unique) := by
  let f (i j : I) (x : X) := decide ((M x).act (basis i) j = (M x).act (origin I) j)
  have he (i j : I) : Sig A (evalCost d+evalCost d+1) (f i j) :=
    (act_const M h (basis i) j).two (act_const M h (origin I) j)
      (fun a b => decide (a=b))
  have hh := all_signals (fun i x => decide (∀ j, f i j x = true))
    (fun i => all_signals (f i) (he i))
  have hn := (ok_sig M h).two hh and
  simp only [zero_add,f,decide_eq_true_eq] at hn
  exact hn

def solveCost (u r : ℕ) := r * stepCost u + lastCost u

theorem singleton_net (rows : X → Fin r → Row I)
    (h : ∀ j, visible A (fun x => rows x j)) :
    ∃ f : X → Bool, Sig A (solveCost d r) f ∧
        ∀ x, f x = true ↔ ∃! y, accepts (rows x) y :=
  ⟨fun x => (solve (rows x)).unique,
    (solve_net rows h).link (unique_sig _ (feeds.refl _)),
    fun x => is_unique (solve_spec (rows x))⟩

end Ret

omit [DecidableEq I] [Fintype I] in
theorem accepts_append {l : ℕ} (a : Fin r → Row I) (b : Fin l → Row I)
    (z : V I) : accepts (Fin.append a b) z ↔ accepts a z ∧ accepts b z := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd l i),
           fun i => by simpa using h (Fin.natAdd r i)⟩
  · rintro ⟨ha,hb⟩ i
    cases i using Fin.addCases with
    | left j => simpa using ha j
    | right j => simpa using hb j

def outputBank (a : X → Fin r → Row I) : Bank X :=
  ports fun x (j : Fin r × Option I) => coeff (a x j.1) j.2

theorem test_net {l n : ℕ} (a : X → Fin r → Row I) (b : Fin l → Row I)
    (ha : Net A n (outputBank a)) :
    ∃ f : X → Bool, Sig A (n + Ret.solveCost (Fintype.card I) (r+l)) f ∧
      ∀ x, f x = true ↔ ∃! z, accepts (a x) z ∧ accepts b z := by
  let rows x := Fin.append (a x) b
  have hh (j : Fin (r+l)) : Ret.visible (outputBank a) (fun x => rows x j) := by
    intro k
    cases j using Fin.addCases with
    | left i =>
      simp only [rows,Fin.append_left]
      exact wire ⟨(i,k),rfl⟩
    | right i =>
      simp only [rows,Fin.append_right]
      exact fixed _ _
  obtain ⟨f,hf,hgood⟩ := Ret.singleton_net rows hh
  refine ⟨f,ha.link hf,fun x => ?_⟩
  simp only [hgood,rows,accepts_append]
end
end Iso
