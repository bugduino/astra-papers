import Work

/-!
Cost of generating the source circuit for one fixed tape verifier.
We count table access to a fixed finite transition table as one probe.
For the initial word, even if each length query scans the list, each
formula uses at most four full scans. Dispatch for the transition
uses 2s state/symbol pairs. Arithmetic on indices is at word cost.
-/
namespace Study003.Work
open Tape Compiler Gates Witness Witness.Tree

section
variable {d r m b t : ℕ → ℕ}

theorem tree_poly (hr : Poly r) (hb : Poly b) : Poly (fun n => treeLimit (r n) (b n)) :=
  (((Poly.const 2).mul hb).add (.const 1)).mul
    (hr.add ((Poly.const 4).mul (hb.add (.const 1))))

theorem map_poly (hm : Poly m) (hb : Poly b) : Poly (fun n => mapLimit (m n) (b n)) :=
  (Poly.const 1).add (hm.mul (((Poly.const 2).mul hb).add (.const 2)))

theorem layer_poly (hd : Poly d) (hr : Poly r) (hm : Poly m) (hb : Poly b) :
    Poly (fun n => layerLimit (d n) (r n) (m n) (b n)) :=
  (Poly.const 1).add (hm.mul ((((hd.add (hm.add (.const 1))).add
    (tree_poly ((map_poly hm hb).add hr) hb)).add ((hm.mul hb).add (.const 1))).add (.const 1)))

theorem lookup_poly (hr : Poly r) (hb : Poly b) (ht : Poly t) :
    Poly (fun n => lookupLimit (r n) (b n) (t n)) :=
  hr.add (ht.mul ((hb.add hr).add (.const 1)))

theorem tick_poly (hr : Poly r) (hb : Poly b) (ht : Poly t) :
    Poly (fun n => tickLimit (r n) (b n) (t n)) :=
  (((Poly.const 1).add (hb.mul (((Poly.const 2).mul
    ((lookup_poly hr hb ht).add hb)).add (.const 2)))).add
    ((hb.add (ht.mul hb)).add (.const 1))).add (.const 1)
end

variable (p : Family)

/-- Number of registers and maximum transition formula size. -/
def regs (n : ℕ) := p.states + (2*p.ticks n + 1)
def formulaSize := 1 + p.states*2*7

def initCharge (n : ℕ) := 4*n + 24
def stepCharge := 64*(p.states*2 + 1)

def initWork (x : List Bool) : Cost :=
  layerWork (initCharge x.length) 1 (regs p x.length)
    (first p.machine (p.ticks x.length) (load x (p.width x.length)) ∘ (register _ _).symm)

def stepWork (n : ℕ) : Cost :=
  layerWork (stepCharge p) 2 (regs p n)
    (nextBit p.machine (p.ticks n) ∘ (register _ _).symm)

def sourceCost (x : List Bool) : ℕ :=
  let v := p.circuit x
  let c := clockWork v.start v.step (initWork p x) (stepWork p x.length) v.ticks
  c.make + c.read

def readLimit (n : ℕ) := mapLimit (regs p n) 1 + mapLimit (regs p n) (formulaSize p)

def sourceLimit (n : ℕ) : ℕ :=
  layerLimit (initCharge n) 1 (regs p n) 1 +
  layerLimit (stepCharge p) 2 (regs p n) (formulaSize p) + 1 +
  p.ticks n * tickLimit (readLimit p n) (p.resource n) (p.ticks n) +
  lookupLimit (readLimit p n) (p.resource n) (p.ticks n)

theorem source_poly : Poly (sourceLimit p) := by
  have hm : Poly (regs p) := (Poly.const p.states).add
    (((Poly.const 2).mul p.ticks_poly).add (.const 1))
  have hr : Poly (readLimit p) := (map_poly hm (.const 1)).add (map_poly hm (.const _))
  have ha := layer_poly (((Poly.const 4).mul .id).add (.const 24)) (.const 1) hm (.const 1)
  have hc := layer_poly (.const (stepCharge p)) (.const 2) hm (.const (formulaSize p))
  exact (((ha.add hc).add (.const 1)).add
    (p.ticks_poly.mul (tick_poly hr p.resource_poly p.ticks_poly))).add
      (lookup_poly hr p.resource_poly p.ticks_poly)

theorem source_bound (x : List Bool) : sourceCost p x ≤ sourceLimit p x.length := by
  let n := x.length
  have hi : (initWork p x).make ≤ layerLimit (initCharge n) 1 (regs p n) 1 ∧
      (initWork p x).read ≤ mapLimit (regs p n) 1 :=
    layer_bound _ _ _ _ (fun _ => first_size _ _ _ _)
  have hs : (stepWork p n).make ≤ layerLimit (stepCharge p) 2 (regs p n) (formulaSize p) ∧
      (stepWork p n).read ≤ mapLimit (regs p n) (formulaSize p) :=
    layer_bound _ _ _ _ (fun _ => next_size _ _ _)
  have hc : (p.circuit x).Bounded (p.resource n) :=
    bounded _ _ _
  have h := clock_bound (p.circuit x).start (p.circuit x).step
    (initWork p x) (stepWork p n) (p.ticks n) (readLimit p n) (p.resource n)
    (hi.2.trans (Nat.le_add_right ..)) (hs.2.trans (Nat.le_add_left ..)) hc.1 hc.2.1
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add hi.1 hs.1) _) _) _)

/-- Pairing the work bound with the semantics of the generated
circuit and its designated output, for every input and witness. -/
theorem source :
    Poly (sourceLimit p) ∧ ∀ x : List Bool,
    sourceCost p x ≤ sourceLimit p x.length ∧
    ∀ w : Env (p.width x.length),
      (p.circuit x).test.eval w (p.circuit x).index = true ↔
      accepts p.machine (p.ticks x.length) (load x (p.width x.length)) w := by
  refine ⟨source_poly p,fun x => ⟨source_bound p x,fun w => ?_⟩⟩
  rw [Verifier.correct]
  exact check_iff _ _ _ _

#print axioms source
end Study003.Work
