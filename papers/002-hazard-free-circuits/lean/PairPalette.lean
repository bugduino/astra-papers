import PairDimensions

/-! The palette in the concrete kit numbers its maps even if two maps
return identical colors. It uses each field element and each map number
exactly once in the respective generating lists. -/
namespace Hazard.Machine
open Cell Build Packing Public Recolor

theorem full_length {K : Type} [Fintype K] {l : List K} (nd : l.Nodup)
    (all : ∀ x, x ∈ l) : l.length = Fintype.card K := by
  classical
  have E : l.toFinset = Finset.univ := by ext; simp [all]
  rw [← List.toFinset_card_of_nodup nd,E,Finset.card_univ]

theorem levels {b n : ℕ} (p : Kit n b) :
    letI := p.field
    letI := p.eqD
    letI := p.sizeK
    letI := p.sizeD
    letI := p.sizeJ
    (indices p.data).Nodup ∧ (indices p.data).length =
       Fintype.card p.K ^ Fintype.card p.D * Fintype.card p.J := by
  letI := p.field
  letI := p.eqD
  letI := p.sizeK
  letI := p.sizeD
  letI := p.sizeJ
  have H := p.good
  have eq : (values p.data).length = Fintype.card p.K ^ Fintype.card p.D := by
    rw [values,functions_length,full_length H.nf H.allField,full_length H.nd H.allDims]
  have nd : (values p.data).Nodup := by
    apply List.nodup_iff_injective_get.mpr
    apply ((Fintype.bijective_iff_surjective_and_card _).mpr ?_).1
    exact ⟨fun f => List.mem_iff_get.mp (values_all H f),by simp [eq,Fintype.card_fun]⟩
  exact ⟨nd.product H.nm,by rw [indices,List.length_product,eq,full_length H.nm H.allMaps]⟩

def menuSize (b : ℕ) :=
  let q := Fintype.card (Alphabet b)
  q ^ Naming.radix (b+1) * ((3*q+1)*3^(2*(b+1))+1)

def names (b : ℕ) :=
  let p := concreteKit (n:=0) (b:=b) (Nat.zero_le _)
  letI := p.field
  letI := p.eqD
  indices p.data

theorem names_eq {n b : ℕ} (sz : n ≤ 2^2^b) :
    let p := concreteKit sz
    letI := p.field
    letI := p.eqD
    indices p.data = names b := by rfl

theorem names_length (b : ℕ) : (names b).length = menuSize b := by
  let p := concreteKit (n:=0) (b:=b) (Nat.zero_le _)
  apply (levels p).2.trans
  change Fintype.card (Alphabet b) ^ Fintype.card (Fin (Naming.radix (b+1))) *
    Fintype.card (Fin (Build.Greedy.maps (b+1) (BinaryField.Elem.entries
      (BinaryField.Elem.modulus (16*(b+1)^5)))).length) = _
  rw [Fintype.card_fin,Fintype.card_fin,Build.Greedy.maps_len]
  rfl

theorem names_nodup (b : ℕ) : (names b).Nodup :=
  (levels (concreteKit (n:=0) (b:=b) (Nat.zero_le _))).1

theorem menuSize_le (b : ℕ) : menuSize b ≤ 2^(37*(b+1)) := by
  let p := concreteKit (n:=0) (b:=b) (Nat.zero_le _)
  letI := p.field
  letI := p.eqD
  letI := p.sizeK
  letI := p.sizeD
  letI := p.sizeJ
  rw [← names_length]
  exact index_bound p.good

theorem named {A : Type} [DecidableEq A] (l : List A) (nd : l.Nodup) :
    series (fun j => num j.val) (List.finRange l.length) = palette l := by
  apply congrArg line
  apply List.ext_getElem
  · simp
  · intro j h h'
    simp [List.idxOf_getElem,nd]

#print axioms names_length

end Hazard.Machine
