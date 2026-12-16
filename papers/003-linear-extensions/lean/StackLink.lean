import StackAtoms

/-! Composition and loops. The factor five pays for the branch test,
its output move, two moves in the scan, and the next loop test. -/
namespace Study003.Stacks.Compiled
open Register
variable {A B C D : Type} [Size A] [Size B] [Size C] [Size D]

theorem seq {o : Op A B} {u : Op B C} (h : Compiled o) (g : Compiled u) :
    Compiled (o.seq u) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  refine ⟨p.seq q,fun x => ?_⟩
  obtain ⟨a,ma,ha⟩ := hp x
  obtain ⟨b,mb,hb⟩ := hq (o.run x).1
  exact ⟨a+1+b,by simp only [Op.run]; omega,ha.seq hb⟩

theorem par {o : Op A B} {u : Op C D} (h : Compiled o) (g : Compiled u) :
    Compiled (o.par u) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  refine ⟨p.parallel q,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨a,ma,ha⟩ := hp x
  obtain ⟨b,mb,hb⟩ := hq y
  exact ⟨a+b,by simp only [Op.run]; omega,ha.par hb⟩

theorem branch {o u : Op A B} (h : Compiled o) (g : Compiled u) :
    Compiled (.branch o u) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  refine ⟨p.branch q,?_⟩
  rintro ⟨(_|_),x⟩
  · obtain ⟨a,ma,ha⟩ := hq x
    exact ⟨a+1+1,by simp [Op.run]; omega,ha.no p⟩
  · obtain ⟨a,ma,ha⟩ := hp x
    exact ⟨a+1+1,by simp [Op.run]; omega,ha.yes q⟩

theorem scan {o u : Op A A} (h : Compiled o) (g : Compiled u) :
    Compiled (.scan o u) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  let f := fun b : Bool => if b then o.run else u.run
  let a := p.branch q
  have H (bs : Bits) (x : A) : ∃ t, t ≤ 5*(walk f bs x).2 ∧
      a.Cycle bs (encode x) t (encode (walk f bs x).1) := by
    induction bs generalizing x with
    | nil => exact ⟨1,by simp [walk],a.nil _⟩
    | cons b bs ih =>
      obtain ⟨r,mr,hr⟩ := ih (f b x).1
      have step : ∃ j, j ≤ 5*(f b x).2+2 ∧
          a.Runs (flagged b (encode x)) j (encode (f b x).1) := by
        cases b
        · obtain ⟨j,mj,hj⟩ := hq x
          exact ⟨j+1+1,by simp [f]; omega,hj.no p⟩
        · obtain ⟨j,mj,hj⟩ := hp x
          exact ⟨j+1+1,by simp [f]; omega,hj.yes q⟩
      obtain ⟨j,mj,hj⟩ := step
      exact ⟨1+j+1+r+1,by rw [walk]; dsimp only; omega,Box.cons hj hr⟩
  refine ⟨a.scan,?_⟩
  rintro ⟨bs,x⟩
  obtain ⟨t,mt,ht⟩ := H bs x
  exact ⟨t,mt,Box.close ht⟩

theorem count {o : Op A A} (h : Compiled o) : Compiled (.count o) := by
  obtain ⟨p,hp⟩ := scan h h
  have eq (n : ℕ) (x : A) :
      (Op.scan o o).run (List.replicate n true,x) = repeatOp o.run n x := by
    simp only [Op.run,ite_self]
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,walk,repeatOp,ih]
  refine ⟨p,?_⟩
  rintro ⟨n,x⟩
  have H := hp (List.replicate n true,x)
  rw [eq] at H
  exact H

#print axioms count
#print axioms scan

end Study003.Stacks.Compiled
