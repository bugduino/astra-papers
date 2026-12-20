import CubicWindows
namespace Astra.Finite.Cubic
noncomputable section
open Classical Finset Lex Interval
set_option synthInstance.maxSize 8192
variable {i N : ℕ}

theorem histories (cfg : Setup i) (fit : 4096*M i ≤ N) :
    ∃ (B : Finset (V (J i N))) (t : V (J i N)) (ix : I i → J i N) (A : D i → V (I i)),
      let F := project ix B
      Face (cfg.family fit) B t ∧ Binary F ∧ 2^(M i/2) ≤ F.card ∧
      (∀ j, Flat F (A j)) ∧
      ∀ f, Supports F f → ∀ (l : Ledger (I i)) u, Legal l → Wire l u → Near f u →
        Rate (few (E:=F) l (windows i) (span i) (g i) A) (2/2^(R i*windows i)) := by
  obtain ⟨B,t,ix,A,face,binary,card,flat,plan⟩ := prepared cfg fit
  refine ⟨B,t,ix,A,face,binary,card,flat,?_⟩
  intro f hs l u ok wire near
  refine blocks A flat binary hs ok wire near ?_ plan
  rw [(lengths i).1]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (room_windows i)).trans card
#print axioms histories
end
end Astra.Finite.Cubic
