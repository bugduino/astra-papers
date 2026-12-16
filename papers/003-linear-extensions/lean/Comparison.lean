import MatrixOutput

/-!
Cost of materializing a matrix after the three compiler passes.
Indices, register reads, Boolean operations, visits to list nodes and
comparisons of atomic tags count as word operations. We account for a
fresh distinct-name scan per literal in the dense reindexing pass and
a single construction of both lookup arrays for matrix emission.
-/
namespace Study003.Stream.Matrix
open Tape Graph Representation
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem short_flat {rs : Rows V} (h : Short rs) : rs.flatten.length ≤ 4 * rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr,hs⟩ := List.forall_mem_cons.mp h
    have := ih hs
    rw [List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem short_of {n : ℕ} {o : Emit.Output (Fin n)} {bound : ℕ} {tie positive : Prop}
    (h : Represents o bound tie positive) : Short o.rows ∧ o.rows.length ≤ bound := by
  obtain ⟨bs,s,_,_,_,rfl,hl,_⟩ := h
  change Short (Emit.rename (Emit.wire bs) (Alloc.graph bs s)) ∧ _
  constructor
  · intro xs hx
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx
    rw [List.length_map]
    exact Alloc.short bs s ys hy
  · simp only [Alloc.Vertex,Fintype.card_sum,Fintype.card_fin] at hl
    simp only [Emit.rename,List.length_map]
    omega

theorem bit_mono {n m : ℕ} (h : n ≤ m) : bitCost n ≤ bitCost m := by
  unfold bitCost
  gcongr

theorem bit_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => bitCost (f n)) :=
  h.add (((h.mul h).add (h.add h)).add (.const 1))

/-- Charge table construction, label comparisons during deduplication
and the scan of up to four neighbors in every matrix entry. -/
def matrixWork (rs : Rows V) :=
  let m := rs.length + (ids rs).length
  12*(rs.length + rs.flatten.length + 1) + distinctWork rs.flatten +
    64 * bitCost m

def matrixLimit (n : ℕ) :=
  12*(n+4*n+1) + (1 + 4*n*(4*n+2)) + 64 * bitCost (n+4*n)

theorem matrix_bound {rs : Rows V} (hs : Short rs) {n : ℕ} (hl : rs.length ≤ n) :
    matrixWork rs ≤ matrixLimit n := by
  have ht := (short_flat hs).trans (Nat.mul_le_mul_left 4 hl)
  have he : (ids rs).length ≤ 4*n := (List.dedup_sublist _).length_le.trans ht
  have hb := bit_mono (Nat.add_le_add hl he)
  have hd := distinct_bound rs.flatten
  unfold matrixWork matrixLimit
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add (by gcongr) (hd.trans (by gcongr)))
    (Nat.mul_le_mul_left _ hb)

theorem matrix_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => matrixLimit (f n)) := by
  have g := (Poly.const 4).mul h
  exact (((Poly.const 12).mul ((h.add g).add (.const 1))).add
    ((Poly.const 1).add (g.mul (g.add (.const 2))))).add
      ((Poly.const 64).mul (bit_poly (h.add g)))

/-- The factor 3r+1 bounds literal positions plus the distinguished
name. At each position we allow constructing the entire name list,
scanning the deduplicated list, and rebuilding the affected atom.
Each comparison can descend through the two circuits' local tags. -/
def indexWork (r tags : ℕ) :=
  let m := 3*r+1
  (tags+12) * (m+1) * (1 + m*(m+2) + 10*(m+1))

theorem index_mono {r t s u : ℕ} (h : r ≤ t) (k : s ≤ u) : indexWork r s ≤ indexWork t u := by
  unfold indexWork
  dsimp only
  gcongr

theorem index_poly {f g : ℕ → ℕ} (h : Poly f) (k : Poly g) :
    Poly (fun n => indexWork (f n) (g n)) := by
  have m := ((Poly.const 3).mul h).add (.const 1)
  exact ((k.add (.const 12)).mul (m.add (.const 1))).mul
    (((Poly.const 1).add (m.mul (m.add (.const 2)))).add ((Poly.const 10).mul (m.add (.const 1))))

variable (a b : Program)
def work (x : List Bool) :=
  let u := a.generate x
  let v := b.generate x
  let o := Dense.instanceOf a b x
  EndToEnd.work a b x + indexWork o.rows.length (depth u.gates + depth v.gates) +
    matrixWork o.output.rows

def limit (n : ℕ) :=
  let d := a.family.size b.family n
  EndToEnd.limit a b n + indexWork (4*d) (d+2) + matrixLimit (a.family.vertices b.family n)

theorem work_poly : Poly (limit a b) := by
  have h := a.family.size_poly b.family
  exact ((EndToEnd.poly a b).add (index_poly ((Poly.const 4).mul h) (h.add (.const 2)))).add
    (matrix_poly (a.family.reduction b.family).1)

theorem work_bound (x : List Bool) : work a b x ≤ limit a b x.length := by
  have H := Dense.instance_correct a b x
  have e := EndToEnd.budget_bound a b x
  have hs := short_of H.2.2
  have hh : depth (a.generate x).gates + depth (b.generate x).gates ≤
      a.family.size b.family x.length + 2 := by
    rw [depth_eq,depth_eq]
    unfold Compiler.budget at e
    omega
  exact Nat.add_le_add (Nat.add_le_add (EndToEnd.work_bound a b x) (index_mono H.2.1 hh))
    (matrix_bound hs.1 hs.2)

/-- The output is a single binary word for both tests. The matrix
reader and the witness verifier are fixed, independent of the two source
machines. The polynomial for charged work depends on those machines. -/
theorem comparisons :
    Poly (limit a b) ∧ Poly (fun n => bitCost (a.family.vertices b.family n)) ∧
    ∀ x : List Bool,
      work a b x ≤ limit a b x.length ∧
      (build a b x).length ≤ bitCost (a.family.vertices b.family x.length) ∧
      Target (build a b x) (a.family.vertices b.family x.length)
        (a.family.accepted x = b.family.accepted x)
        (a.family.accepted x > b.family.accepted x) ∧
      ∀ t : Uniform.Test,
        (Uniform.gap (build a b x) t = 0 ↔ a.family.accepted x = b.family.accepted x) ∧
        (Uniform.gap (build a b x) t > 0 ↔ a.family.accepted x > b.family.accepted x) := by
  refine ⟨work_poly a b,bit_poly (a.family.reduction b.family).1,fun x => ?_⟩
  rw [build_eq]
  have h := target a b x
  refine ⟨work_bound _ _ x,?_,h,gaps h⟩
  exact (length_matrix _ _ _).le.trans (bit_mono (length_of h))

/-- The finite program representation covers every source family. -/
theorem all_machines (u v : Family) :
    ∃ c d : Program, c.family = u ∧ d.family = v ∧ Poly (limit c d) ∧
      ∀ x : List Bool, work c d x ≤ limit c d x.length ∧
        Target (build c d x) (u.vertices v x.length)
          (u.accepted x = v.accepted x) (u.accepted x > v.accepted x) ∧
        ∀ t : Uniform.Test,
          (Uniform.gap (build c d x) t = 0 ↔ u.accepted x = v.accepted x) ∧
          (Uniform.gap (build c d x) t > 0 ↔ u.accepted x > v.accepted x) := by
  obtain ⟨c,rfl⟩ := Program.realize u
  obtain ⟨d,rfl⟩ := Program.realize v
  obtain ⟨hp,_,h⟩ := comparisons c d
  exact ⟨c,d,rfl,rfl,hp,fun x => ⟨(h x).1,(h x).2.2⟩⟩

#print axioms build
#print axioms comparisons
#print axioms all_machines

end Study003.Stream.Matrix
