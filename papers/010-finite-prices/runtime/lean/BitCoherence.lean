import BitUnique
import BitTests
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

variable {N M u v : ℕ} {a b k i x y z : Word}
lemma Count.eq (p : Count N a x u) (q : Count M a y v) : x = y := by
  induction p generalizing y v with
  | stop => cases q; rfl
  | more _ h ih =>
    cases q with
    | more s l => cases ih s; exact h.eq l
lemma Take.eq (p : Take N k a x u) (q : Take M k a y v) : x = y := by
  induction p generalizing y v with
  | stop => cases q; rfl
  | more _ h _ ih =>
    cases q with
    | more _ l q => cases h.eq l; rw [ih q]
def printStep (N : ℕ) (w : Writer) (e : Env) : Stepper :=
  fun i a r t => ∃ x y k j, Exec N w.pos (i::e) x k ∧ Exec N w.neg (i::e) y j ∧
    r = a ++ send x y ∧ t = k+j
lemma Print.sweep {w : Writer} {e : Env} (p : Print N w e k i x u) :
    Sweep N (printStep N w e) k [] i x u := by
  induction p with
  | start => exact .start
  | @next i j a b c r s t _ h g f l _ ih =>
    rw [show r+s+t+1 = r+(s+t)+1 by omega]
    exact .next ih h g ⟨_,_,_,_,f,l,rfl,rfl⟩
lemma Write.eq {w : Writer} {e : Env} (p : Write N w e x u) (q : Write M w e y v) : x = y := by
  obtain ⟨_,_,_,h,s,_⟩ := p
  obtain ⟨_,_,_,g,r,_⟩ := q
  cases deterministic N M _ h g
  apply Sweep.eq _ s.sweep r.sweep
  rintro _ _ _ _ _ _ ⟨_,_,_,_,a,b,rfl,_⟩ ⟨_,_,_,_,c,d,rfl,_⟩
  rw [deterministic N M _ a c,deterministic N M _ b d]

/-- Changing the cost or space witnesses cannot change the result. -/
theorem singleTape {s : Sampler} (p : SampleRun s a b k x u)
    (q : SampleRun s a b k y v) : x = y := by
  obtain ⟨N,_,_,_,_,_,_,_,_,_,h,l,g,f,d,_⟩ := p
  obtain ⟨M,_,_,_,_,_,_,_,_,_,h',l',g',f',d',_⟩ := q
  cases h.eq h'
  cases l.eq l'
  cases deterministic N M _ g g'
  cases f.eq f'
  exact d.eq d'
theorem singleTest {c : Code} (p : DecideRun c k x u) (q : DecideRun c k y v) : x = y := by
  obtain ⟨N,_,_,_,_,h,d,_⟩ := p
  obtain ⟨M,_,_,_,_,g,e,_⟩ := q
  cases h.eq g
  exact deterministic N M _ d e
#print axioms singleTape
#print axioms singleTest
end PriceTime.Binary
