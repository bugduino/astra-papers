import PairWriter

/-! Running the two polarities in order and writing the shared parity
network. There is one Boolean tag on each gate. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

def ids (a : Ids) := Cell.pair (num a.1) (num a.2)

variable {I : Type} {t : Task I} {n : I → ℕ} {a : I → Ids} {b : I → Bool}

theorem Runs.sel (p : Runs t (fun i => ids (a i))) (h : Runs t (fun i => Cell.flag (b i))) :
    Runs t (fun i => num (Direct.sel (a i) (b i))) :=
  (Runs.cond h p.snd p.fst).cast (fun i => by cases b i <;> rfl)

theorem signed {f : ∀ i, Bool → Write (n i)} (h : ∀ b, Writes t (fun i => f i b))
    (s : ∀ i, Bank (n i)) (H : Runs t (fun i => tape (s i)))
    (B : Fits t (fun i => (runPair (f i) (s i)).1.length)) :
    Runs t (fun i => result ids (runPair (f i) (s i))) := by
  have x := (h false).here (s:=s) H (B.mono fun _ => (h true).grows _ _)
  have y := (h true).here (s:=fun i => (f i false (s i)).1) x.fst B
  exact y.fst.both (x.snd.both y.snd)

theorem Writes.bit {p : ∀ i, Fin (n i)} (u : Runs t (fun i => num (p i).val))
    (z : Runs t (fun i => ids (a i))) (b : Bool) :
    Writes t (fun i => bitStep (p i) (a i) b) := by
  have H (v : Bool) := Runs.literal (t:=t) (Cell.flag v)
  exact Writes.binary (H true)
    (Writes.binary (H false) (Writes.input (p:=p) u (H true)) (Writes.use (z.sel (H (!b)))))
    (Writes.binary (H false) (Writes.input (p:=p) u (H false)) (Writes.use (z.sel (H b))))

theorem bit_grow {m : ℕ} (p : Fin m) (z : Ids) (s : Bank m) :
    s.length ≤ (runPair (bitStep p z) s).1.length := by
  simp only [runPair,bitStep,binary,Direct.use,Direct.input,Bool.false_eq_true,if_false,if_true,
    List.length_cons]
  omega

theorem suffix_parity {m : ℕ} {l u : List (Fin m)} (h : u <:+ l) (s : Bank m) :
    (pairParity u s).1.length ≤ (pairParity l s).1.length := by
  obtain ⟨xs,rfl⟩ := h
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.cons_append,pairParity]
    exact ih.trans (bit_grow ..)

theorem parity_grow {m : ℕ} (l : List (Fin m)) (s : Bank m) :
    s.length ≤ (pairParity l s).1.length := by
  have H := suffix_parity (show [] <:+ l from List.nil_suffix) s
  exact (show s.length ≤ (pairParity [] s).1.length from Nat.le_add_right _ 2).trans H

theorem Writes.parity {xs : ∀ i, List (Fin (n i))}
    (L : Runs t (fun i => series (fun j => num j.val) (xs i)))
    (len : Fits t (fun i => (xs i).length)) (p : Runs t (fun i => Cell.flag (b i))) :
    Writes t (fun i => Direct.parity (xs i) (b i)) := by
  refine ⟨fun _ _ => parity_grow ..,?_⟩
  intro J r a s w B
  let val (j : J) (l : List (Fin (n (a j)))) := result ids (pairParity l (s j))
  have start : Runs r (fun j => val j []) :=
    signed (f:=fun _ v => Direct.constant (!v))
      (fun _ => Writes.constant (Runs.literal _)) s w
      (B.mono fun _ => suffix_parity List.nil_suffix _)
  have X : Runs r (fun j => val j ((xs (a j)).foldr List.cons [])) := by
    apply Runs.fold (B:=fun j => List (Fin (n (a j)))) (fun j => xs (a j))
      (fun _ j => num j.val) val (fun _ => []) (fun _ => List.cons)
      (L.pull a) (len.pull a) start
    intro K q z x us hs u v
    have e (k : K) : (us k).foldr List.cons [] = us k := by
      induction us k <;> simp_all only [List.foldr_nil,List.foldr_cons]
    simp only [e] at v ⊢
    let T (k : K) := pairParity (us k) (s (z k))
    exact signed (f:=fun k => bitStep (x k) (T k).2)
      (fun _ => Writes.bit (p:=x) (a:=fun k => (T k).2) u v.snd _)
      (fun k => (T k).1) v.fst ((B.pull z).mono fun k => suffix_parity (hs k) _)
  have E (j : J) : (xs (a j)).foldr List.cons [] = xs (a j) := by
    induction xs (a j) <;> simp_all only [List.foldr_nil,List.foldr_cons]
  simp only [E] at X
  exact X.fst.both (Runs.sel (a:=fun j => (pairParity (xs (a j)) (s j)).2) X.snd (p.pull a))

#print axioms Writes.parity

end Hazard.Machine
