import BitControl
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

lemma Sim.tail {c : Code} (h : Works c) : Works c.tail := by
  intro N v r w
  rw [Code.time] at w
  have b : Room N (words v.tail) := by
    cases v with
    | nil => exact roomNil _
    | cons x v => exact fun a m => r a (List.mem_cons_of_mem _ m)
  obtain ⟨i,t,q⟩ := h N _ b (by omega)
  refine ⟨i+1,?_,by rw [Code.time]; omega⟩
  rw [Code.run,Exec]; exact ⟨_,by simpa [words] using t,rfl⟩
lemma Sim.bin (o : Op) {p q : Code} (a : Works p) (b : Works q) : Works (.bin o p q) := by
  intro N v r w
  rw [Code.time] at w
  obtain ⟨i,t,m⟩ := a N v r (by omega)
  obtain ⟨j,u,k⟩ := b N v r (by omega)
  refine ⟨i+j+1,?_,by rw [Code.time]; omega⟩
  rw [Code.run,Exec]
  exact ⟨_,_,_,_,t,u,call o ((fitsTime _ _).trans (by omega)) ((fitsTime _ _).trans (by omega)),rfl⟩

lemma Sim.power {p q : Code} (a : Works p) (b : Works q) : Works (.power p q) := by
  intro N v r w
  let k := q.run v
  let x := p.run v
  let C := (width x*(k+1)+width k+1)^2
  change p.time v+q.time v+(k+1)*C ≤ N at w
  obtain ⟨i,t,m⟩ := a N v r (by omega)
  obtain ⟨j,u,h⟩ := b N v r (by omega)
  have f := (powCharge x k).trans (show (k+1)*C ≤ N by omega)
  have big : 1 ≤ C := (show 1 ≤ width x*(k+1)+width k+1 by omega).trans (square _)
  have e : width k ≤ N := by omega
  obtain ⟨l,s,z⟩ := sweep (N:=N) (l:=k) (powerStep N (encode x))
    (fun j => x^j) (fun _ => C) (fun j hj => (wmono hj.le).trans e) (by
      intro j hj
      have m := (wpow x j).trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ (show j ≤ k+1 by omega)))
      have a : width x ≤ N := (fitsTime p v).trans (by omega)
      dsimp only; rw [pow_succ]
      exact ⟨0,⟨call .times (by omega : width (x^j) ≤ N) a,rfl⟩,by omega⟩)
  simp only [pow_zero,enc1] at s
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at z
  refine ⟨i+j+l+1,?_,?_⟩
  · rw [Exec,Code.run]; exact ⟨_,_,_,_,_,t,u,s,rfl⟩
  · change _ ≤ 2*(p.time v+q.time v+(k+1)*C)
    rw [Nat.succ_mul k]; omega

lemma Sim.loop {n a p : Code} (u : Works n) (b : Works a) (c : Works p) :
    Works (.loop n a p) := by
  intro N v r h
  let k := n.run v
  let f := advance (a.run v) (fun j s => p.run (s::j::v))
  let C j := p.time (f j::j::v)+(width k+width (f j)+width (f (j+1))+1)^2
  change n.time v + a.time v + ∑ j ∈ range k, C j ≤ N at h
  obtain ⟨i,t,m⟩ := u N v r (by omega)
  obtain ⟨j,w,z⟩ := b N v r (by omega)
  have e : width k ≤ N := (fitsTime n v).trans (by omega)
  obtain ⟨l,s,hl⟩ := sweep (N:=N) (l:=k) (fun l y => Exec N p (y::l::words v)) f C
    (fun j hj => (wmono hj.le).trans e) (by
      intro j hj
      have q := (item C hj).trans (show ∑ j ∈ range k, C j ≤ N by omega)
      unfold C at q
      have x := square (width k+width (f j)+width (f (j+1))+1)
      obtain ⟨t,a,d⟩ := c N (f j::j::v)
        ((r.cons ((wmono hj.le).trans e)).cons (by omega)) (by omega)
      exact ⟨_,a,by unfold C; omega⟩)
  refine ⟨i+j+l+1,?_,?_⟩
  · rw [Exec,Code.run]; exact ⟨_,_,_,_,_,t,w,s,rfl⟩
  · change _ ≤ 2*(n.time v+a.time v+∑ j ∈ range k,C j); omega
end PriceTime.Binary
