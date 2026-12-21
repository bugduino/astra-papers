import BitSigned
import Emit
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

/-- At each step, run the two components at the current binary index.
    The append records newly emitted bits on a write-only output tape. -/
inductive Print (N : ℕ) (w : Writer) (v : Env) (bound : Word) : Word → Word → ℕ → Prop
 | start : Print N w v bound [] [] 0
 | next {j l o x y i t k} :
   Print N w v bound j o i → j ≠ bound → Call N .plus j [true] l →
   Exec N w.pos (j::v) x t → Exec N w.neg (j::v) y k →
   sendCost x y ≤ 8*(N+1) →
   Print N w v bound l (o ++ send x y) (i+t+k+1)

def Write (N : ℕ) (w : Writer) (v : Env) (out : Word) (t : ℕ) :=
  ∃ k i j, Exec N w.len v k i ∧ Print N w v k k out j ∧ t=i+j+1

lemma print_ok (w : Writer) (v : List ℕ) (N : ℕ) (r : Room N (words v))
    (h : w.cost v ≤ N) :
    ∃ t, Write N w (words v) (stream (w.run v) (w.len.run v)) t ∧ t ≤ 2*w.cost v := by
  let k := w.len.run v
  let C := fun j => w.pos.time (j::v)+w.neg.time (j::v)+
    (width k+width (w.pos.run (j::v))+width (w.neg.run (j::v))+1)^2
  change w.len.time v+∑ j ∈ range k,C j ≤ N at h
  obtain ⟨i,u,l⟩ := simulate w.len N v r (by omega)
  have f : width k ≤ N := (fitsTime _ _).trans (by omega)
  have aux (m : ℕ) (b : m ≤ k) :
      ∃ j, Print N w (words v) (encode k) (encode m) (stream (w.run v) m) j ∧
        j ≤ 2*∑ j ∈ range m, C j := by
    induction m with
    | zero => rw [enc0]; exact ⟨_,.start,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨j,o,z⟩ := ih (by omega)
      have a : width m ≤ N := (wmono (by omega : m ≤ k)).trans f
      have q := (item C b).trans (show ∑ j ∈ range k,C j ≤ N by omega)
      unfold C at q
      obtain ⟨i1,e1,t1⟩ := simulate w.pos N (m::v) (r.cons a) (by omega)
      obtain ⟨i2,e2,t2⟩ := simulate w.neg N (m::v) (r.cons a) (by omega)
      have s := send_bill ((fitsTime w.pos (m::v)).trans (by omega : w.pos.time (m::v) ≤ N))
        ((fitsTime w.neg (m::v)).trans (by omega))
      have tmp := Print.next o (fun e => Nat.ne_of_lt b (enc_inj e)) (incr a) e1 e2 s
      rw [send_ok] at tmp
      exact ⟨_,tmp,by rw [sum_range_succ]; unfold C at *; omega⟩
  obtain ⟨j,o,z⟩ := aux k le_rfl
  exact ⟨_,⟨_,_,_,u,o,rfl⟩,by change _ ≤ 2*(w.len.time v + ∑ j ∈ range k,C j); omega⟩

/-- The fair-bit count is obtained from the two input tapes alone.
    No extra length, rank, shape or advice parameter is supplied. -/
structure Sampler where
  request : Code
  prices : Writer

def SampleRun (p : Sampler) (x y random out : Word) (time : ℕ) : Prop :=
  ∃ N n b k seed i j a u t,
    Count N x n i ∧ Count N y b j ∧ Exec N p.request [n,b] k a ∧
    Take N k random seed u ∧ Write N p.prices [seed,n,b] out t ∧
    slotCost N * (i+j+a+u+t+1) ≤ time

lemma roomParse {N n : ℕ} (h : n+1 ≤ N) : width n ≤ N :=
  (Nat.succ_le_succ (Nat.log_le_self _ _)).trans h
def budget (N : ℕ) := slotCost N * (8*(N+1))
lemma budgetPoly {p : ℕ → ℕ} (h : Poly p) : Poly (fun x => budget (p x)) := by
  have a := (h.sum h).sum (.num 1)
  have b := h.sum (.num 2)
  have c := ((Poly.num 8).mul (a.mul a)).sum (b.mul b)
  simp only [budget,slotCost,allowance,pow_two]
  exact ((Poly.num 128).mul (c.sum (.num 1))).mul ((Poly.num 8).mul (h.sum (.num 1)))

theorem sample_ok (p : Sampler) (n b k seed N : ℕ)
    (h : p.request.run [n,b] = k) (r : seed < 2^k)
    (a : n+1 ≤ N) (d : b+1 ≤ N) (e : k+1 ≤ N)
    (u : p.request.time [n,b] ≤ N) (v : p.prices.cost [seed,n,b] ≤ N) :
    SampleRun p (marks n) (marks b) (pad k seed)
      (stream (p.prices.run [seed,n,b]) (p.prices.len.run [seed,n,b])) (budget N) := by
  have room : Room N (words [n,b]) := ((roomNil _).cons (roomParse d)).cons (roomParse a)
  obtain ⟨i,g,l⟩ := simulate p.request N [n,b] room u
  rw [h] at g
  obtain ⟨j,f,t⟩ := print_ok p.prices [seed,n,b] N (room.cons ((width_le r.le).trans e)) v
  exact ⟨N,_,_,_,_,_,_,_,_,_,parse a,parse d,g,fairInput e r,f,
    Nat.mul_le_mul_left _ (by omega)⟩
end PriceTime.Binary
