import BitRanges
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

lemma depthPop {n N : ℕ} (h : width (n+1) ≤ N) : Call N .minus (encode (n+1)) [true] (encode n) := by
  rw [←enc1]
  exact call .minus h (one ((wpos _).trans h))
lemma forkRun {a b c d f : Code} (ha : Works a) (hb : Works b)
    (hc : Works c) (hd : Works d) (hf : Works f) (N : ℕ) :
    let g := ForkOps.mk a.run b.run c.run d.run f.run
    let h := ForkOps.mk a.time b.time c.time d.time f.time
    ∀ n s, g.ticks h n s ≤ N →
      ∃ k, Branch N (Exec N a) (Exec N b) (Exec N c) (Exec N d) (Exec N f)
        (encode n) (encode s) (encode (g.go n s)) k ∧ k ≤ 2*g.ticks h n s := by
  intro g h n
  induction n with
  | zero =>
    intro s _
    have t : 1 ≤ forkCharge 0 s s := Nat.pow_pos (Nat.succ_pos _)
    rw [enc0,ForkOps.go,ForkOps.ticks]; exact ⟨_,.leaf,by omega⟩
  | succ n ih =>
    intro s p
    let u := a.run [n,s]
    let x := g.go n u
    let v := b.run [x,n,s]
    let y := g.go n v
    let r := c.run [n,s]
    let z := g.go n r
    let t := d.run [z,n,s]
    let w := g.go n t
    let out := f.run [w,z,y,x,n,s]
    let C := width (n+1)+width s+width out+1
    let cost := a.time [n,s]+b.time [x,n,s]+c.time [n,s]+d.time [z,n,s]+
      f.time [w,z,y,x,n,s]+C^2+(g.ticks h n u+g.ticks h n v+g.ticks h n r+g.ticks h n t)
    change cost ≤ N at p
    change ∃ k, Branch N _ _ _ _ _ _ _ (encode out) k ∧ k ≤ 2*cost
    dsimp only [cost] at p ⊢
    have l := (square C).trans (show C^2 ≤ N by omega)
    dsimp only [C] at l
    have depth : width (n+1) ≤ N := by omega
    have e : Room N (words [n,s]) :=
      ((roomNil _).cons (by omega : width s ≤ N)).cons ((wmono (Nat.le_succ n)).trans depth)
    have wx : width x ≤ N := (wfork g h n u).trans (by omega)
    have wy : width y ≤ N := (wfork g h n v).trans (by omega)
    have wz : width z ≤ N := (wfork g h n r).trans (by omega)
    have ww : width w ≤ N := (wfork g h n t).trans (by omega)
    obtain ⟨i1,e1,w1⟩ := ha N [n,s] e (by omega)
    obtain ⟨i2,e2,w2⟩ := hb N [x,n,s] (e.cons wx) (by omega)
    obtain ⟨i3,e3,w3⟩ := hc N [n,s] e (by omega)
    obtain ⟨i4,e4,w4⟩ := hd N [z,n,s] (e.cons wz) (by omega)
    obtain ⟨i5,e5,w5⟩ := hf N [w,z,y,x,n,s] ((((e.cons wx).cons wy).cons wz).cons ww) (by omega)
    obtain ⟨j1,q1,r1⟩ := ih u (by omega)
    obtain ⟨j2,q2,r2⟩ := ih v (by omega)
    obtain ⟨j3,q3,r3⟩ := ih r (by omega)
    obtain ⟨j4,q4,r4⟩ := ih t (by omega)
    simp only [words_cons,words_nil] at e1 e2 e3 e4 e5
    exact ⟨_,Branch.node (by simp) (depthPop depth) e1 q1 e2 q2 e3 q3 e4 q4 e5,by omega⟩

lemma Sim.fork {n s a b c d f : Code} (hn : Works n) (hs : Works s) (ha : Works a) (hb : Works b)
    (hc : Works c) (hd : Works d) (hf : Works f) : Works (.fork n s a b c d f) := by
  intro N v r w
  rw [Code.time] at w
  obtain ⟨i,t,l⟩ := hn N v r (by omega)
  obtain ⟨j,u,h⟩ := hs N v r (by omega)
  obtain ⟨k,z,p⟩ := forkRun ha hb hc hd hf N (n.run v) (s.run v) (by omega)
  exact ⟨i+j+k+1,by rw [Code.run,Exec]; exact ⟨_,_,_,_,_,t,u,z,rfl⟩,
    by rw [Code.time]; omega⟩

theorem simulate (c : Code) : Works c := by
  induction c with
  | val k =>
    intro N v r w
    change width k ≤ N at w
    exact ⟨1,by rw [Exec,Code.run]; exact ⟨(length_le _).trans w,rfl,rfl⟩,
      by rw [Code.time]; have := wpos k; omega⟩
  | arg k =>
    intro N v r w
    rw [Code.time] at w
    refine ⟨1,?_,by rw [Code.time]; omega⟩
    rw [Exec,Code.run]; refine ⟨by omega,r,?_,rfl⟩
    simp only [words,List.getElem?_map]
    cases v[k]? <;> simp
  | tail _ h => exact Sim.tail h
  | bin o _ _ a b => exact Sim.bin o a b
  | power _ _ a b => exact Sim.power a b
  | last _ _ a b => exact Sim.last a b
  | total _ _ a b => exact Sim.total a b
  | loop _ _ _ a b c => exact Sim.loop a b c
  | fork _ _ _ _ _ _ _ a b c d e f g => exact Sim.fork a b c d e f g
#print axioms simulate
end PriceTime.Binary
