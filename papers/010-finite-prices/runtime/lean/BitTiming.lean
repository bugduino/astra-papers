import BitDispatch
namespace PriceTime.Binary.Meter
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {N i j k l t : ℕ} {x y z u v r a b : Word} {e : Env}

lemma pow (N : ℕ) (x : Word) : Advances N (powerStep N x) (mulBy x) := by
  rintro _ _ _ _ ⟨a,rfl⟩
  have := a.cost.trans (bounds N).1
  exact ⟨_,⟨a.out,rfl⟩,by omega⟩
lemma add {p q : Engine} (h : Covers N p q) (e : Env) :
    Advances N (sumStep N p e) (addIn q e) := by
  rintro _ _ _ _ ⟨_,u,v⟩
  obtain ⟨_,r,w⟩ := h u
  have := v.cost.trans (bounds N).1
  exact ⟨_,⟨_,_,r,v.out,rfl⟩,by omega⟩
lemma seek {p q : Engine} (h : Covers N p q) (e : Env) :
    Advances N (searchStep p e) (searchStep q e) := by
  rintro _ _ _ _ ⟨_,u,v⟩
  obtain ⟨_,r,w⟩ := h u
  exact ⟨_,⟨_,r,v⟩,by omega⟩
lemma iterate {p q : Engine} (h : Covers N p q) (e : Env) :
    Advances N (fun l y => p (y::l::e)) (fun l y => q (y::l::e)) := by
  intro _ _ _ _ u
  obtain ⟨_,r,w⟩ := h u
  exact ⟨_,r,by omega⟩

/-- Eliminate all slot and space witnesses from the controller. -/
theorem expand (N : ℕ) (c : Code) : Covers N (Exec N c) (Run c) := by
  obtain ⟨a,b,d,_⟩ := bounds N
  induction c with
  | val k =>
    intro e x t h
    rw [Exec] at h; obtain ⟨g,rfl,rfl⟩ := h
    unfold Fits at g
    simp only [Run,(copy_ok _).1,(copy_ok _).2,mul_one,slot]
    exact ⟨_,⟨trivial,rfl⟩,by omega⟩
  | arg k =>
    intro e x t h; rw [Exec] at h; obtain ⟨u,v,rfl,rfl⟩ := h
    obtain ⟨p,q⟩ := fetch_ok k v
    have := q.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ u)).trans b)
    rw [Run]; exact ⟨_,⟨p.symm,rfl⟩,by rw [slot,mul_one]; omega⟩
  | tail _ h =>
    intro e x t g; rw [Exec] at g; obtain ⟨_,u,rfl⟩ := g
    obtain ⟨_,r,w⟩ := h u
    rw [Run]; exact ⟨_,⟨_,r,rfl⟩,by rw [mul_add,mul_one]; rw [slot] at *; omega⟩
  | bin o _ _ h g =>
    intro e x t l; rw [Exec] at l; obtain ⟨_,_,_,_,u,v,y,rfl⟩ := l
    obtain ⟨_,r,w⟩ := h u
    obtain ⟨_,s,z⟩ := g v
    have := y.cost
    rw [Run]; exact ⟨_,⟨_,_,_,_,r,s,y.out,rfl⟩,by simp only [mul_add,mul_one,slot] at *; omega⟩
  | power _ _ h g =>
    intro e x t l; rw [Exec] at l; obtain ⟨_,_,_,_,_,u,v,y,rfl⟩ := l
    obtain ⟨_,r,w⟩ := h u
    obtain ⟨_,s,z⟩ := g v
    obtain ⟨_,j,k⟩ := done (pow _ _) y
    rw [Run]; exact ⟨_,⟨_,_,_,_,_,r,s,j,rfl⟩,by simp only [mul_add,mul_one,slot] at *; omega⟩
  | last _ _ h g =>
    intro e x t l; rw [Exec] at l; obtain ⟨k,_,_,_,u,v,y,rfl⟩ := l
    obtain ⟨_,r,w⟩ := h u
    obtain ⟨_,m,z⟩ := done (seek g e) y
    have : (inc k).ticks ≤ allowance N := v.cost
    rw [Run]; exact ⟨_,⟨_,_,_,_,r,v.out,m,rfl⟩,by simp only [mul_add,mul_one,slot] at *; omega⟩
  | total _ _ h g =>
    intro e x t l; rw [Exec] at l; obtain ⟨k,_,_,_,u,v,y,rfl⟩ := l
    obtain ⟨_,r,w⟩ := h u
    obtain ⟨_,m,z⟩ := done (add g e) y
    have : (inc k).ticks ≤ allowance N := v.cost
    rw [Run]; exact ⟨_,⟨_,_,_,_,r,v.out,m,rfl⟩,by simp only [mul_add,mul_one,slot] at *; omega⟩
  | loop _ _ _ h g f =>
    intro e x t l; rw [Exec] at l; obtain ⟨_,_,_,_,_,u,v,y,rfl⟩ := l
    obtain ⟨_,r,w⟩ := h u
    obtain ⟨_,s,z⟩ := g v
    obtain ⟨_,j,k⟩ := done (iterate f _) y
    rw [Run]; exact ⟨_,⟨_,_,_,_,_,r,s,j,rfl⟩,by simp only [mul_add,mul_one,slot] at *; omega⟩
  | fork _ _ _ _ _ _ _ h g a b c d f =>
    intro e x t l; rw [Exec] at l; obtain ⟨_,_,_,_,_,u,v,y,rfl⟩ := l
    obtain ⟨_,r,w⟩ := h u
    obtain ⟨_,s,z⟩ := g v
    obtain ⟨_,j,k⟩ := tree a b c d f y
    rw [Run]; exact ⟨_,⟨_,_,_,_,_,r,s,j,rfl⟩,by simp only [mul_add,mul_one,slot] at *; omega⟩
#print axioms expand
end PriceTime.Binary.Meter
