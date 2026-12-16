import PairCompiler

/-! Composition with the hazard semantics and size theorem for shared
DAGs. One code and both exponents are chosen before the input circuit. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor Packing

def Correct (d : ℕ) (x : Case) (out : Bank x.n) :=
  valid out ∧ out.length ≤ 2^(d*x.k)*(x.n+1)^d*(x.src.length+1) ∧
  (∀ a : Fin x.n → Bool, signal out (fun i => some (a i)) = signal x.src (fun i => some (a i))) ∧
  ∀ w : Word (Fin x.n), (stars w).card ≤ x.k → ∀ v : Bool,
    signal out w = some v ↔ ∀ a, Ext w a → signal x.src (fun i => some (a i)) = some v

def Uniform := ∃ (code : Code) (c d : ℕ), ∀ x : Case, ∃ out : Bank x.n,
  (run code x.input).1 = tape out ∧
  (run code x.input).2 ≤ 2^(c*x.k)*(x.n+x.src.length+1)^c ∧ Correct d x out

variable {sc : Schedules} {C U V : Case → Type} [∀ i, DecidableEq (C i)]
    {p : ∀ x : Case, Plan (Fin x.n) (C x) (U x) (V x)} {cs : ∀ i, List (C i)}
    {e : ∀ i, C i → Cell} {u : ∀ i, U i → Cell} {v : ∀ i, V i → Cell}

theorem correct (r : Sched sc) (h : Palette C U V p cs e u v) :
    ∃ d : ℕ, ∀ x : Case,
      Correct d x (Direct.finish (Direct.assemble (sc x) (p x) (cs x) x.src)) := by
  obtain ⟨d,H⟩ := uniform_cost
  refine ⟨d+2,fun x => ?_⟩
  have E := H x.n x.k x.pos x.le _ _ _ (sc x) (p x) (cs x) x.src
    (r.small x) (h.small x) (h.size x) (h.full x)
  have S := synth_safe (r.valid x) (h.sound x) (h.full x) x.src
  obtain ⟨hv,hl,W⟩ := finish_ok (assemble_ok (sc x) (p x) (cs x) x.src (h.full x) [])
  refine ⟨hv,?_,?_,?_⟩
  · let m := 2^(d*x.k)*(x.n+1)^d*(x.src.length+1)
    have pos : 0 < m := by unfold m; positivity
    have le : 4 ≤ 2^(2*x.k)*(x.n+1)^2 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 2 ≤ 2*x.k by have := x.pos; omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have Z : 2^((d+2)*x.k)*(x.n+1)^(d+2)*(x.src.length+1) =
        (2^(2*x.k)*(x.n+1)^2)*m := by
      unfold m
      rw [add_mul,pow_add,pow_add]
      ring
    have T : (synth (sc x) (p x) (cs x) x.src).cost ≤ m := E.1
    rw [Z]
    exact hl.trans ((show 2*(synth (sc x) (p x) (cs x) x.src).cost+1 ≤ 4*m by omega).trans
      (Nat.mul_le_mul_right _ le))
  · intro a
    rw [signal_in x.src x.ok x.nonempty]
    exact (W _).trans ((S.2 _ (by simp) _).mpr (by
      intro y ext
      rw [show y = a from funext (fun i => ext i _ rfl)]))
  · intro w hw b
    rw [W]
    exact (S.2 w hw b).trans (by simp only [signal_in x.src x.ok x.nonempty,Option.some.injEq,Ext])

theorem uniform_of_tables (r : Sched sc) (h : Palette C U V p cs e u v) : Uniform := by
  obtain ⟨d,H⟩ := correct r h
  let out (x : Case) := Direct.finish (Direct.assemble (sc x) (p x) (cs x) x.src)
  have B : Fits compiler (fun x => (out x).length) := by
    have M : Fits compiler (fun x => 2^(d*x.k)*(x.n+1)^d) := by
      refine ⟨d,fun x => ?_⟩
      apply le_trans _ (Nat.pow_le_pow_left x.large d)
      change _ ≤ (2^x.k*(x.n+1))^d
      rw [mul_pow,← pow_mul,mul_comm x.k]
    exact (M.times (sourceOK.bound.plus (Fits.const 1))).mono fun x => (H x).2.1
  obtain ⟨q,E,c,L⟩ := (generate r h).finish B
  refine ⟨q,c,d,fun x => ⟨out x,E x,(L x).trans ?_,H x⟩⟩
  change (2^x.k*(x.n+x.src.length+1))^c ≤ _
  rw [mul_pow,← pow_mul,mul_comm x.k]

#print axioms uniform_of_tables

end Hazard.Machine
