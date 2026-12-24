import LeafCounts
import TwoHeights
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {A S T P Q : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q]

namespace Scheme
variable [Fintype A] [Fintype S] [Fintype T] {F : Scheme A S P} {G : Scheme A T Q}

def wholeLetters (H : Scheme A S P) :=
  ∀ c, ∃ n : ℕ, H.kernelSize c = Fintype.card A ^ n

theorem single_whole (A : Type) [AddCommGroup A] [Fintype A] (h : ℝ) :
    (single A h).wholeLetters := by
  intro c
  exact ⟨0,by rw [kernel_single,pow_zero]⟩

theorem wholeLetters.copy (hf : F.wholeLetters) (hg : G.wholeLetters) :
    (F.copy G).wholeLetters := by
  intro c
  obtain ⟨i,hi⟩ := hf c
  obtain ⟨j,hj⟩ := hg c
  exact ⟨i+j, by rw [kernel_copy,hi,hj,pow_add]⟩

theorem wholeLetters.splitLetter (hf : F.wholeLetters) (hg : G.wholeLetters) :
    (F.splitLetter G).wholeLetters := by
  intro c
  obtain ⟨i,hi⟩ := hf c
  obtain ⟨j,hj⟩ := hg c
  rw [kernel_split,hi,hj]
  split
  · exact ⟨i+j,by rw [one_mul,pow_add]⟩
  · exact ⟨i+j+1,by rw [pow_succ',pow_add]⟩

theorem wholeLetters.switch {U V D E : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup D] [AddCommGroup E] [Fintype U] [Fintype V]
    {B : Scheme A U D} {N : Scheme A V E} (hf : F.wholeLetters)
    (hg : G.wholeLetters) (hb : B.wholeLetters) (hn : N.wholeLetters) :
    (switched F G B N).wholeLetters :=
  ((hf.splitLetter hb).copy (hg.splitLetter hn)).copy (hb.splitLetter hn)

end Scheme
end Candidate.Row
