import Pinning
namespace Astra
noncomputable section
open Classical Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- A finite report together with the linear objectives determined by its bits. -/
structure Reading (I : Type) [Fintype I] (D : Set (V I)) (cost : ℕ) where
  Out : Type
  [finite : Fintype Out]
  [inhabited : Nonempty Out]
  code : (I → Bool) → Out
  size : Fintype.card Out ≤ 2^cost
  agrees : ∀ x y, code x = code y → ∀ d ∈ D, form (word x) d = form (word y) d

attribute [instance] Reading.finite Reading.inhabited

variable {D : Set (V I)} {p : L → J → I} {A : L → Set (V J)} {u v : ℕ}

def Reading.both (r : Reading I D u) (p : L → J → I) (s : ∀ l, Reading J (A l) v) :
    Reading I (checkSet D p A) (u + Fintype.card L * v) where
  Out := r.Out × ((l : L) → (s l).Out)
  code x := (r.code x,fun l => (s l).code (x ∘ p l))
  size := by
    rw [Fintype.card_prod,Fintype.card_pi,pow_add,mul_comm (Fintype.card L),pow_mul]
    apply Nat.mul_le_mul r.size
    simpa using prod_le_prod' (s:=univ) (f:=fun i => Fintype.card (s i).Out)
      (g:=fun _ => 2^v) (fun i _ => (s i).size)
  agrees := by
    intro x y he d hd
    rcases hd with hd|⟨l,a,ha,rfl⟩
    · exact r.agrees x y (congrArg Prod.fst he) d hd
    · change (form (word x) ∘ extend (p l)) a = (form (word y) ∘ extend (p l)) a
      rw [form_extend,form_extend]
      exact (s l).agrees _ _ (congrFun (congrArg Prod.snd he) l) _ ha

def Reading.square (r : Reading I D u) :
    Reading (I × I) (gridD D D) (2 * Fintype.card I * u) where
  Out := (I → r.Out) × (I → r.Out)
  code x := (fun i => r.code (fun j => x (i,j)),fun j => r.code (fun i => x (i,j)))
  size := by
    rw [Fintype.card_prod,Fintype.card_fun,← pow_two,show 2 * Fintype.card I * u =
      u * Fintype.card I * 2 by ring,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left r.size _) _
  agrees := by
    intro x y he d hd
    rcases hd with ⟨i,a,ha,rfl⟩|⟨j,a,ha,rfl⟩
    · change (form (word x) ∘ extend (fun j => (i,j))) a =
        (form (word y) ∘ extend (fun j => (i,j))) a
      rw [form_extend,form_extend]
      exact r.agrees _ _ (congrFun (congrArg Prod.fst he) i) a ha
    · change (form (word x) ∘ extend (fun i => (i,j))) a =
        (form (word y) ∘ extend (fun i => (i,j))) a
      rw [form_extend,form_extend]
      exact r.agrees _ _ (congrFun (congrArg Prod.snd he) j) a ha

#print axioms Reading.square
#print axioms Reading.both
end
end Astra
