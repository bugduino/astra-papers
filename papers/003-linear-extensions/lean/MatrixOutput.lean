import BinaryReduction
import UniformWork

/-!
Translate the emitted neighbor lists into the row-major bit matrix used
by the uniform target verifier. Lower labels are row positions. Only
the upper names are deduplicated.
-/
namespace Study003.Stream.Matrix
open Graph Orders Representation Uniform
variable {V U : Type} [DecidableEq V]

def ids (rs : Rows V) := rs.flatten.dedup

abbrev Slots (rs : Rows V) := Fin rs.length ⊕ Fin (ids rs).length

def edgeBit (rs : Rows V) : Slots rs → Slots rs → Bool
  | .inl a,.inr b => decide ((ids rs).get b ∈ rs.get a)
  | _,_ => false

def markedBit (rs : Rows V) (z : V) : Slots rs → Bool
  | .inl _ => false
  | .inr i => decide ((ids rs).get i = z)

def data (rs : Rows V) (x y : V) : Cell (rs.length+(ids rs).length) → Bool
  | .inl (i,j) => edgeBit rs (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  | .inr (.inl i) => markedBit rs x (finSumFinEquiv.symm i)
  | .inr (.inr i) => markedBit rs y (finSumFinEquiv.symm i)

def matrix (rs : Rows V) (x y : V) :=
  pack (rs.length+(ids rs).length) (data rs x y)

theorem describes_of {A : Type} [Fintype A] {n : ℕ} (f : Cell n → Bool)
    (R : A → A → Prop) (z : Bool → A) (e : A ≃ Fin n)
    (he : ∀ i j, f (.inl (e i,e j)) = true ↔ R i j)
    (hm : ∀ b i, f (mark b (e i)) = true ↔ i = z b) :
    Describes (pack n f) R z := by
  have h : n = Fintype.card A := by simpa using (Fintype.card_congr e).symm
  subst n
  exact ⟨unpack _ _,e,fun i j => by rw [edge_read _ (unpack _ _),read_pack,he],
    fun b i => by rw [marked_read _ (unpack _ _),read_pack,hm]⟩

variable (f : U → V) (rs : Rows U)

theorem ids_mem (a : V) :
    a ∈ ids (Emit.rename f rs) ↔ ∃ i : Fin rs.length, ∃ u ∈ rs.get i, f u = a := by
  simp only [ids,List.mem_dedup,List.mem_flatten,Emit.rename]
  constructor
  · rintro ⟨ys,hy,ha⟩
    obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    exact ⟨i,List.mem_map.mp ha⟩
  · rintro ⟨i,u,hu,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.get_mem rs i,rfl⟩,List.mem_map.mpr ⟨u,hu,rfl⟩⟩

noncomputable def upper (hf : Function.Injective f) (hc : ∀ u, ∃ i, Rel rs i u) :
    U ≃ Fin (ids (Emit.rename f rs)).length := by
  let xs := ids (Emit.rename f rs)
  have mem (u : U) : f u ∈ xs := by
    obtain ⟨i,hi⟩ := hc u
    exact (ids_mem _ _ _).mpr ⟨i,u,hi,rfl⟩
  let g := fun u => (⟨xs.idxOf (f u), List.idxOf_lt_length_iff.mpr (mem u)⟩ : Fin xs.length)
  have hg (u) : xs.get (g u) = f u := List.idxOf_get _
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro i j h
    apply hf
    rw [← hg,← hg,h]
  · intro i
    obtain ⟨_,u,_,hu⟩ := (ids_mem _ _ _).mp (List.get_mem xs i)
    refine ⟨u,Fin.ext ?_⟩
    change xs.idxOf (f u) = _
    rw [hu]
    exact List.get_idxOf (List.nodup_dedup _) i

variable (hf : Function.Injective f) (hc : ∀ u, ∃ i, Rel rs i u)
noncomputable def slotEquiv (hi : Function.Injective f) (h : ∀ u, ∃ i, Rel rs i u) :
    (Fin rs.length ⊕ U) ≃ Slots (Emit.rename f rs) :=
  Equiv.sumCongr (finCongr (by simp [Emit.rename])) (upper f rs hi h)

theorem upper_get (u : U) :
    (ids (Emit.rename f rs)).get (upper f rs hf hc u) = f u := List.idxOf_get _

theorem edges (i j : Fin rs.length ⊕ U) :
    edgeBit (Emit.rename f rs) (slotEquiv f rs hf hc i) (slotEquiv f rs hf hc j) = true ↔
      twoLevels (Rel rs) i j := by
  rcases i with a|a <;> rcases j with b|b <;>
    simp only [slotEquiv,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
      edgeBit,twoLevels,Bool.false_eq_true,decide_eq_true_eq]
  rw [upper_get]
  simp [Emit.rename,Rel,List.mem_map,hf.eq_iff]

theorem marks (z : U) (i : Fin rs.length ⊕ U) :
    markedBit (Emit.rename f rs) (f z) (slotEquiv f rs hf hc i) = true ↔ i = .inr z := by
  cases i <;> simp only [slotEquiv,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
    markedBit,upper_get,hf.eq_iff,decide_eq_true_eq,Bool.false_eq_true,Sum.inr.injEq,
    reduceCtorEq]

theorem description [Fintype U] (z : Bool → U) (hi : Function.Injective f)
    (h : ∀ u, ∃ i, Rel rs i u) :
    Describes (matrix (Emit.rename f rs) (f (z false)) (f (z true)))
      (twoLevels (Rel rs)) (fun b => .inr (z b)) := by
  apply describes_of _ _ _ ((slotEquiv f rs hi h).trans finSumFinEquiv)
  · intro i j
    simp only [Equiv.trans_apply,data,Equiv.symm_apply_apply]
    exact edges f rs hi h i j
  · intro b i
    cases b <;> simp only [Equiv.trans_apply,mark,data,Equiv.symm_apply_apply,Bool.false_eq_true,if_true,if_false] <;>
      exact marks f rs hi h _ i

#print axioms description

open Alloc Tape

def Target (xs : List Bool) (bound : ℕ) (tie positive : Prop) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (R : A → A → Prop) (z : Bool → A),
    Fintype.card A ≤ bound ∧ Describes xs R z ∧ Nonempty (Ext R (Fintype.card A)) ∧
    ExactTests R (z false) (z true) tie positive

theorem gaps {xs : List Bool} {bound : ℕ} {tie positive : Prop}
    (h : Target xs bound tie positive) :
    ∀ t : Uniform.Test, (Uniform.gap xs t = 0 ↔ tie) ∧ (Uniform.gap xs t > 0 ↔ positive) := by
  obtain ⟨A,inst,R,z,_,hd,he,H⟩ := h
  obtain ⟨u,v,w,k⟩ := Uniform.membership hd H.distinct he
  intro t
  cases t with
  | leaf =>
    have f := H.leafEq
    have g := H.leafGT
    simp only [extensions,Fintype.card_option] at f g
    exact ⟨u.symm.trans f,v.symm.trans g⟩
  | order => exact ⟨w.symm.trans H.probEq,k.symm.trans H.probGT⟩

def exportMatrix {n : ℕ} (o : Emit.Output (Fin n)) := matrix o.rows o.first o.second

theorem target_of {n : ℕ} {o : Emit.Output (Fin n)} {bound : ℕ} {tie positive : Prop}
    (h : Represents o bound tie positive) :
    Target (exportMatrix o) bound tie positive := by
  obtain ⟨bs,s,_,hi,hc,rfl,hl,he⟩ := h
  exact ⟨Vertex bs s,inferInstance,Q bs s,p bs s,hl,description _ _ (Z bs) hi hc,
    two_level_ext (Rel (graph bs s)),he⟩

theorem length_of {xs : List Bool} {bound : ℕ} {tie positive : Prop}
    (h : Target xs bound tie positive) : orderSize xs ≤ bound := by
  obtain ⟨_,_,_,_,hl,hd,_⟩ := h
  exact hd.1.le.trans hl

theorem length_matrix (a : Rows V) (x y : V) :
    (matrix a x y).length = bitCost (orderSize (matrix a x y)) := by
  rw [matrix,unpack,size_pack]

variable (a b : Program)

def transform (x : List Bool) := exportMatrix (Dense.instanceOf a b x).output

theorem target (x : List Bool) :
    Target (transform a b x) (a.family.vertices b.family x.length)
      (a.family.accepted x = b.family.accepted x) (a.family.accepted x > b.family.accepted x) :=
  target_of (Dense.instance_correct a b x).2.2

#print axioms target
#print axioms gaps

/-- Compute the list of distinct names once and use direct indexing when
constructing the dense matrix. -/
def cached {L M : ℕ} (getRow : Fin L → List V) (getName : Fin M → V)
    (x y : V) : Cell (L+M) → Bool :=
  let edge : Fin L ⊕ Fin M → Fin L ⊕ Fin M → Bool
    | .inl a,.inr b => decide (getName b ∈ getRow a)
    | _,_ => false
  let mark : V → Fin L ⊕ Fin M → Bool
    | _,.inl _ => false
    | z,.inr i => decide (getName i = z)
  fun c => match c with
    | .inl (i,j) => edge (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    | .inr (.inl i) => mark x (finSumFinEquiv.symm i)
    | .inr (.inr i) => mark y (finSumFinEquiv.symm i)

def access {J : Type} (xs : List J) : Fin xs.length → J :=
  let a := xs.toArray
  fun i => a[i.val]'(by simp [a])

theorem access_get {J : Type} (xs : List J) : access xs = xs.get := by
  funext i
  simp [access]

def fast (a : Rows V) (x y : V) : List Bool :=
  let labels := ids a
  pack (a.length + labels.length) (cached (access a) (access labels) x y)

theorem fast_eq (a : Rows V) (x y : V) : fast a x y = matrix a x y := by
  unfold fast matrix
  dsimp only
  rw [access_get,access_get]
  congr 1
  funext c
  rcases c with ⟨i,j⟩|i|i
  · simp only [cached,data]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl
  · simp only [cached,data]
    cases finSumFinEquiv.symm i <;> rfl
  · simp only [cached,data]
    cases finSumFinEquiv.symm i <;> rfl

def build (x : List Bool) :=
  let r := (Dense.instanceOf a b x).output
  fast r.rows r.first r.second

theorem build_eq (x : List Bool) : build a b x = transform a b x := fast_eq _ _ _

#print axioms build_eq

end Study003.Stream.Matrix
