import TrajectoryClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
variable {α β : Type} {Γ : Ctx α} {Δ : Ctx β} {g : β → α} {m q t d l r n : α → ℕ}

lemma Rot.extend {I : α → Type} [∀ x, Radix (I x)] {P : Type} [Radix P] {G : ∀ x, Net (I x) P}
    (h : Rot Γ G) (e : Ext Γ Δ g) : Rot Δ (fun y => G (g y)) := by
  intro γ Ξ k f; exact h (e.comp f)
lemma lengthBits (h : Fast Γ n) (s : Small Γ n) :
    Fast Γ (fun x => bits (lev (n x))) ∧ Small Γ (fun x => bits (lev (n x))) := by
  have t := h.add (.num 1)
  have f := (Fast.num 2).power (t.log.add (.num 1)) t.bits
  exact ⟨((Fast.num 184).mul (f.sub (.num 1))).congr fun _ => (bitsValue _).symm,
    ((Small.num 368).mul (s.add (.num 1))).mono fun _ => (Walk.width _).2.1⟩

lemma cubeSize (n : ℕ) : Radix.size (Cube n) = 2^n := (rsize _).trans (cube_card _)
lemma cubeLen (h : Fast Γ n) (s : Small Γ n) :
    Fast Γ (fun x => Radix.size (Cube (n x))) :=
  ((Fast.num 2).power h s).congr fun _ => (cubeSize _).symm

def bitIx {d l : ℕ} (a : Fin d) (b : Fin l) : Fin (bits (lev (d*l))) :=
  Fin.castLE (Walk.width (d*l)).1 (finProdFinEquiv (a,b))
lemma bitValue {d l : ℕ} (x : Cube (bits (lev (d*l)))) (a : Fin d) (b : Fin l) :
    (Walk.read d l x).1 a b = x (bitIx a b) := rfl

lemma readTime (v : Domain Γ (fun y => Fin (d y))) (w : Domain Γ (fun y => Fin (l y)))
    (x : ∀ y, Cube (bits (lev (d y*l y)))) (i : ∀ y, Fin (d y))
    (h : Fast Γ (fun y => Radix.key _ (x y))) (k : Fast Γ (fun y => (i y).val)) :
    Fast Γ (fun y => Radix.key _ ((Walk.read (d y) (l y) (x y)).1 (i y))) := by
  have fl : Fast Γ l := w.length
  have fd : Fast Γ d := v.length
  have r := lengthBits (fd.mul fl) (v.bound.mul w.bound)
  apply w.tabulate _ (.num _)
  intro β Δ g e j hj
  let ix := fun y => bitIx (i (g y)) (j y)
  have ki : Fast Δ (fun y => (ix y).val) := hj.add ((e.fast fl).mul (e.fast k))
  have read := Fast.entry (v:=fun y => x (g y)) (i:=ix) (e.fast h) ki
    (e.fast r.1) (e.small r.2) (.num _)
  exact read.congr fun y => congrArg (Radix.key (ZMod 2)) (bitValue (x (g y)) (i (g y)) (j y)).symm
#print axioms readTime

lemma tableMarks {I B : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (B x)] {P : Type} [Radix P]
    {G : ∀ x, Net (I x) P} (x : ∀ y, Walk.Path (I y) P (m y))
    (f : ∀ y, I y → Fin (d y) → B y)
    (u : Domain Γ (fun y => Fin (m y))) (v : Domain Γ (fun y => Fin (d y)))
    (s : Fast Γ (fun y => Radix.size (I y))) (p : Fast Γ (fun y => Radix.size (B y)))
    (rot : Rot Γ G) (k : Fast Γ (fun y => Radix.key _ (x y)))
    (read : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g →
      ∀ a : ∀ y, I (g y), Fast Δ (fun y => Radix.key _ (a y)) →
      ∀ b : ∀ y, Fin (d (g y)), Fast Δ (fun y => (b y).val) →
      Fast Δ (fun y => Radix.key _ (f (g y) (a y) (b y)))) :
    Fast Γ (fun y => Radix.key _ (fun j : Fin (m y) × Fin (d y) =>
      f y (site (G y) j.1.castSucc (x y)) j.2)) := by
  apply (u.prod v).tabulate _ p
  intro β Δ g e i h
  have z := Fast.parts (v:=i) h (e.fast v.length)
  have w := walkSite (rot.extend e) (e.fast s) (u.extend e) (fun y => x (g y))
    (e.fast k) (fun y => (i y).1) z.1
  exact read e (fun y => site (G (g y)) (i y).1.castSucc (x (g y))) w (fun y => (i y).2) z.2
#print axioms tableMarks

theorem marksTime {x : ∀ y, Moment.Prefix (m y) (d y) (l y)}
    (u : Domain Γ (fun y => Fin (m y))) (v : Domain Γ (fun y => Fin (d y)))
    (w : Domain Γ (fun y => Fin (l y))) (k : Fast Γ (fun y => Radix.key _ (x y)))
    (rot : Rot Γ (fun y => Walk.run (d y*l y))) :
    Fast Γ (fun y => Radix.key _ (Function.uncurry (Moment.marks (x y)))) := by
  have fl : Fast Γ l := w.length
  have fd : Fast Γ d := v.length
  have r := lengthBits (fd.mul fl) (v.bound.mul w.bound)
  have s := cubeLen r.1 r.2
  apply tableMarks (I:=fun y => Cube (bits (lev (d y*l y)))) (P:=Move)
    (B:=fun y => Cube (l y)) x (fun y v => (Walk.read (d y) (l y) v).1)
    u v s (cubeLen fl w.bound) rot k
  intro β Δ g e a ha i hi
  exact readTime (v.extend e) (w.extend e) a i ha hi

theorem routeTime {x : ∀ y, Moment.Prefix (m y) (d y) (l y)}
    (ht : ∀ y, 0 < t y) (room : ∀ y, 2^l y + m y*d y/t y ≤ q y)
    (pad : ∀ y, q y*t y ≤ r y*m y)
    (u : Domain Γ (fun y => Fin (m y))) (v : Domain Γ (fun y => Fin (d y)))
    (w : Domain Γ (fun y => Fin (l y))) (b : Fast Γ t)
    (k : Fast Γ (fun y => Radix.key _ (x y)))
    (rot : Rot Γ (fun y => Walk.run (d y*l y)))
    (i : ∀ y, Fin (q y)) (j : ∀ y, Fin (t y))
    (hi : Fast Γ (fun y => (i y).val)) (hj : Fast Γ (fun y => (j y).val))
    (cap : Small Γ q) :
    Fast Γ (fun y => (publicRoutes (ht y) (room y) (pad y) (x y) (i y) (j y)).val) := by
  have dom : Domain Γ (fun y => Cube (l y)) := by
    refine ⟨cubeLen (n:=l) w.length w.bound,cap.mono ?_,?_⟩
    · intro y; rw [cubeSize]; exact le_trans (Nat.le_add_right ..) (room y)
    · intro y; rw [cubeSize]; exact Nat.two_pow_pos _
  exact publicRouteTime (x:=x) ht room pad u v dom b (marksTime (x:=x) u v w k rot) i j hi hj

#print axioms marksTime
#print axioms routeTime
end
end PriceTime
