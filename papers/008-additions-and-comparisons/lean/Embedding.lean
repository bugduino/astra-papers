import Compile
import Readings
namespace Astra.Cert
noncomputable section
open Classical Finset CNF
variable {I B : Type} [Fintype I] [Fintype B] {n t L : ℕ}

theorem certificate_face (f : (I → Bool) → B → Bool) (hc : Proves (Inputs I) (Signal f) t)
    (b : B → Bool) (hp : 0 < L)
    (hn : Fintype.card I + 3*(t + Fintype.card B) ≤ 4*L)
    (hl : need L (t + Fintype.card B) ≤ L)
    (ix : I ≃ Fin (Fintype.card I)) (pos : I → Fin (4*L))
    (hpos : ∀ i, (pos i).val = (ix i).val) :
    ∃ q : Bits L, ∀ z, z ∈ project (assignment (L:=L) le_rfl ∘ pos)
      (pinned (flagged L) (pins (L:=L) le_rfl) (lock q)) ↔
      ∃ x, f x = b ∧ z = word x := by
  obtain ⟨A,hA,hf⟩ := test_output f hc b
  obtain ⟨F,hF⟩ := cnf_of_clauses A (by omega) (by omega) ix pos hpos
  have hb : need L A.card ≤ L := (Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _).trans hl
  refine ⟨encode F le_rfl hb,fun z => ?_⟩
  let G := pinned (flagged L) (pins (L:=L) le_rfl) (lock (encode F le_rfl hb))
  let p := assignment (L:=L) le_rfl
  have hr (a : V (Fin (4*L))) :
      a ∈ project p G ↔ ∃ x, Satisfies F x ∧ a = word x := by
    have hh := formula_face F (L:=L) le_rfl hb a
    have he : p ∘ Fin.castLE (le_refl (4*L)) = p := rfl
    unfold p at he
    rw [he] at hh
    exact hh
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,he⟩ := (hr _).mp (mem_image.mpr ⟨y,hy,rfl⟩ : y ∘ p ∈ project p G)
    exact ⟨_,(hf _).mp ((hF _).mp ⟨a,ha,rfl⟩),congrArg (fun w => w ∘ pos) he⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (hF x).mpr ((hf x).mpr hx)
    obtain ⟨y,hy,he⟩ := mem_image.mp ((hr (word a)).mpr ⟨a,ha,rfl⟩)
    exact mem_image.mpr ⟨y,hy,congrArg (fun w => w ∘ pos) he⟩

theorem sat_hard {D : Set (V I)} {g ell R u cost : ℕ}
    (r : Reading I D cost) (ob : Obstruction D g ell R)
    (he : 0 < ell) (hr : 0 < R) (budget : ell*R ≤ g)
    (capacity : cost + (u+R) ≤ Fintype.card I)
    (f : (I → Bool) → B → Bool) (hc : Proves (Inputs I) (Signal f) t)
    (same : ∀ x y, f x = f y ↔ r.code x = r.code y)
    (hp : 0 < L) (hn : Fintype.card I + 3*(t + Fintype.card B) ≤ 4*L)
    (hl : need L (t + Fintype.card B) ≤ L) :
    ∃ p : I → Fin (5*L+1), Nonempty (HardFace (flagged L) p g ell R u) := by
  let ix := Fintype.equivFin I
  let pos := Fin.castLE (show Fintype.card I ≤ 4*L by omega) ∘ ix
  let b (c : r.Out) := if h : ∃ x, r.code x = c then f h.choose else fun _ => false
  have hv (x) : f x = b (r.code x) := by
    have hx : ∃ y, r.code y = r.code x := ⟨x,rfl⟩
    rw [show b (r.code x) = f hx.choose by unfold b; rw [dif_pos hx]]
    exact (same _ _).mpr hx.choose_spec.symm
  choose q hq using fun c => certificate_face f hc (b c) hp hn hl ix pos (fun _ => rfl)
  have hc' : Fintype.card r.Out * 2^(u+R) ≤ 2^Fintype.card I :=
    (Nat.mul_le_mul_right _ r.size).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) capacity)
  refine ⟨_,report_face (binary_flagged L) r.code hc' (pins (L:=L) le_rfl) (fun c => lock (q c))
    (fun x => (hq _ _).mpr ⟨x,hv x,rfl⟩) _ ?_ ob he hr budget⟩
  intro c d hd z hz z' hz'
  obtain ⟨x,hx,rfl⟩ := (hq c _).mp hz
  obtain ⟨y,hy,rfl⟩ := (hq c _).mp hz'
  exact r.agrees x y ((same _ _).mp (hx.trans hy.symm)) _ hd

#print axioms sat_hard
end
end Astra.Cert
