import TapeBlocks

/-!
Translate a fixed finite block machine into precisely the binary
single-tape machine used by the verifier unrolling lemma. State
numbers are fixed before the choice of input and coin tape.
-/
namespace Study003.Blocks
open Tape Gates

variable {Q : Type} {k s : ℕ} (m : Device Q k) (e : State Q k ≃ Fin s)

def binary : Machine s where
  start := e (ready k m.start)
  accept := e (ready k m.accept)
  next i b := e (action m (e.symm i) b).1
  write i b := (action m (e.symm i) b).2.1
  move i b := (action m (e.symm i) b).2.2.z
  local_move := by
    intro i b
    cases (action m (e.symm i) b).2.2 <;> simp [Dir.z]

def project (c : Cursor Q k) : Config s :=
  ⟨e c.state,fun i => c.tape (i+c.head)⟩

theorem project_tick (c : Cursor Q k) :
    tick (binary m e) (project e c) = project e (tickBit m c) := by
  simp only [tick,binary,project,zero_add,Equiv.symm_apply_apply,tickBit]
  congr 1
  funext i
  rw [← add_assoc,add_right_comm i c.head,Function.update_apply]
  split <;> split <;> first | rfl | omega

theorem project_many (c : Cursor Q k) (t : ℕ) :
    (tick (binary m e))^[t] (project e c) = project e ((tickBit m)^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,project_tick]

theorem packed_update (u : Bits) (a : Letter k) (d : Dir) (i : ℤ) :
    pack k (fun z => fill a u 0 (z+k*d.z)) i =
      if i+d.z = 0 then a else pack k u (i+d.z) := by
  funext j
  have H : i*k + (j.val:ℤ)+k*d.z = (i+d.z)*k + (j.val:ℤ) := by ring
  simp only [pack,H]
  by_cases h : i+d.z = 0
  · rw [if_pos h,h,zero_mul,zero_add,fill,dif_pos (by omega)]
    simp
  · have hn : ¬ (((0:ℕ) : ℤ) ≤ (i+d.z)*k + (j.val:ℤ) ∧
        (i+d.z)*k + (j.val:ℤ) < (k:ℤ)) := by
      rcases lt_or_gt_of_ne h with neg|pos
      · have := mul_le_mul_of_nonneg_right (show i+d.z ≤ -1 by omega)
          (show 0 ≤ (k:ℤ) by omega)
        rw [neg_one_mul] at this
        omega
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ i+d.z by omega)
          (show 0 ≤ (k:ℤ) by omega)
        rw [one_mul] at this
        omega
    rw [if_neg h,fill,dif_neg hn]; rfl

def Matches (v : Config s) (c : Scene Q k) : Prop :=
  v.state = e (ready k c.state) ∧ pack k v.tape = c.tape

theorem simulate (v : Config s) (c : Scene Q k) (h : Matches e v c) :
    Matches e ((tick (binary m e))^[period k] v) (step m c) := by
  obtain ⟨q,t⟩ := c
  obtain ⟨r,u⟩ := v
  obtain ⟨hr,ht⟩ := h
  change r = e (ready k q) at hr
  change pack k u = t at ht
  subst r t
  have start : (⟨e (ready k q),u⟩ : Config s) = project e ⟨ready k q,0,u⟩ := by
    simp [project]
  rw [start,project_many,one_block]
  exact ⟨rfl,funext (packed_update _ _ _)⟩

theorem simulate_many (v : Config s) (c : Scene Q k) (h : Matches e v c) (t : ℕ) :
    Matches e ((tick (binary m e))^[t*period k] v) ((step m)^[t] c) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Nat.succ_mul, Nat.add_comm,Function.iterate_add_apply,Function.iterate_succ_apply']
    exact simulate _ _ _ _ ih

variable {w : ℕ}

def init (l : Init w) (x : Env w) : Scene Q k :=
  ⟨m.start,pack k (fun i => Sum.elim id x (l i))⟩

theorem same_accepts (l : Init w) (x : Env w) (t : ℕ) :
    accepts (binary m e) (t*period k) l x ↔ ((step m)^[t] (init m l x)).state = m.accept := by
  have h := simulate_many m e (initial (binary m e) l x) (init m l x) ⟨rfl,rfl⟩ t
  rw [accepts,h.1]
  change e (ready k _) = e (ready k _) ↔ _
  rw [e.apply_eq_iff_eq]
  simp [ready]

#print axioms simulate_many
#print axioms same_accepts

/-- Use one binary family for all inputs. Its witness width is unchanged,
including the zero-width case, and its time is multiplied by 3(k+1).
No assumption is made about the clock being a halting time. -/
theorem translate [Fintype Q] [DecidableEq Q] (width clock : ℕ → ℕ) (hw : Poly width) (ht : Poly clock) :
    ∃ p : Family, p.width = width ∧ p.ticks = (fun n => clock n * period k) ∧
      ∀ xs : List Bool, p.accepted xs =
        Fintype.card {u : Env (width xs.length) //
          ((step m)^[clock xs.length] (init m (load xs (width xs.length)) u)).state = m.accept} := by
  classical
  let code := Fintype.equivFin (State Q k)
  let p : Family := ⟨_,binary m code,width,fun n => clock n * period k,hw,ht.mul (.const _)⟩
  refine ⟨p,rfl,rfl,fun xs => ?_⟩
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv (fun u => same_accepts m code _ u _)

#print axioms translate

end Study003.Blocks
