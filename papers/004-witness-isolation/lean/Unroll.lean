import Tape
namespace Iso.Tape
noncomputable section

variable {Q X : Type} [Fintype Q] [DecidableEq Q] (M : Machine Q)
  (c : X → State Q)
local notation "q" => Fintype.card Q

def headCost (a : ℕ) := controlCost a + controlCost a + 0 + 0 + 4
def cellCost (a : ℕ) := controlCost a + controlCost a + 0 + controlCost a + 4
def layer (a t : ℕ) := a*controlCost a+(headCost a + 2*t*cellCost a)

omit [Fintype Q] in
theorem old {k : ℕ} (e : Bool) (j : ℕ) (h : j < k) :
    Sig (visible c k) 0 (fun x => (c x).side e j) := wire (.inr (.inr ⟨(e,⟨j,h⟩),rfl⟩))

theorem head_sig (k : ℕ) :
    Sig (visible c (k+1)) (headCost q) (fun x => (advance M (c x)).head) := by
  have hd := control c (k+1) M.move
  have hn := hd.mux (old c true 0 (by omega)) (old c false 0 (by omega))
  have he (x : X) : (advance M (c x)).head =
      if M.move (c x).control (c x).head then (c x).side true 0 else (c x).side false 0 := by
    simp only [advance]
    cases M.move (c x).control (c x).head <;> rfl
  simp_rw [he]
  exact hn

theorem side_sig (k : ℕ) (p : Bool × Fin k) :
    Sig (visible c (k+1)) (cellCost q)
      (fun x => (advance M (c x)).side p.1 p.2.val) := by
  let e := p.1
  let j := p.2.val
  have hj : j < k := p.2.isLt
  have hp (i : ℕ) (hi : i < k) :
      Sig (visible c (k+1)) (controlCost q)
      (fun x => push (M.write (c x).control (c x).head) ((c x).side e) i) := by
    cases i with
    | zero => exact control c (k+1) M.write
    | succ i => exact (old c e i (by omega)).allow (Nat.zero_le _)
  have he := control c (k+1) (fun z b => decide (M.move z b = e))
  have hh := he.mux (old c e (j+1) (by omega)) (hp j hj)
  simpa only [e,j,decide_eq_true_eq,advance,cellCost] using hh

theorem layer_net (k : ℕ) :
    Net (visible c (k+1)) (layer q k) (visible (fun x => advance M (c x)) k) := by
  have hs : Net (visible c (k+1)) (q*controlCost q)
      (ports (fun x i => decide ((advance M (c x)).control = i))) :=
    parallel (fun i => control c (k+1) (fun z b => decide (M.next z b = i)))
  have ht := parallel (x:=fun x (p : Bool × Fin k) => (advance M (c x)).side p.1 p.2.val)
    (side_sig M c k)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ht
  exact hs.join ((head_sig M c k).join ht)

theorem run_net {n w t : ℕ} (j k : ℕ) (hk : k+j ≤ t) :
    Net (reads (Fin n) (Fin w)) (j*layer q t)
      (visible (fun x => run M (initial M x) j) k) := by
  induction j generalizing k with
  | zero =>
    rw [zero_mul]; exact start M
  | succ j ih =>
    have prev := ih (k+1) (by omega)
    rw [add_mul,one_mul]
    have hn : layer q k ≤ layer q t := Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))) _) _
    exact prev.link ((layer_net M _ k).allow hn)

def timeCost (a t : ℕ) := t * layer a t + controlCost a

theorem simulation (n w t : ℕ) :
    Sig (reads (Fin n) (Fin w)) (timeCost q t) (verify M t) :=
  (run_net M t 0 (by simp : 0+t ≤ t)).link
    (control _ 0 (fun z _ => M.final z))

theorem poly_time (a : ℕ) {t : ℕ → ℕ} (h : Poly t) :
    Poly (fun n => timeCost a (t n)) :=
  (h.times ((Poly.const (a*controlCost a)).plus
    ((Poly.const (headCost a)).plus (((Poly.const 2).times h).times (Poly.const (cellCost a))))))
    |>.plus (Poly.const (controlCost a))

end
end Iso.Tape
