import Shrink
import SAT

/-! Extract a single satisfiable hard formula *before* fixing any
outer address length. The scale and cost calculations use Study 008. -/
namespace Astra.Share
noncomputable section
open Classical Finset CNF Cert
variable {I B : Type} [Fintype I] [Fintype B] {t L : ℕ}

theorem hard_fiber {D : Set (V I)} {g ell R u cost : ℕ}
    (r : Reading I D cost) (ob : Obstruction D g ell R)
    (he : 0 < ell) (hr : 0 < R) (budget : ell*R ≤ g)
    (capacity : cost + (u+R) ≤ Fintype.card I)
    (f : (I → Bool) → B → Bool) (hc : Proves (Inputs I) (Signal f) t)
    (same : ∀ x y, f x = f y ↔ r.code x = r.code y)
    (hp : 0 < L) (hn : Fintype.card I + 3*(t + Fintype.card B) ≤ 4*L)
    (hl : need L (t + Fintype.card B) ≤ L) :
    ∃ c, need L c ≤ L ∧ ∃ F : Formula (4*L) c, Needs F (ell*u) := by
  let ix := Fintype.equivFin I
  let pos := Fin.castLE (show Fintype.card I ≤ 4*L by omega) ∘ ix
  have cap : Fintype.card r.Out * 2^(u+R) ≤ 2^Fintype.card I :=
    (Nat.mul_le_mul_right _ r.size).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) capacity)
  obtain ⟨b,hb⟩ := big_fiber r.code cap
  obtain ⟨x,hx⟩ := card_pos.mp ((pow_pos (by decide : 0 < (2:ℕ)) _).trans_le hb)
  have ex := (mem_filter.mp hx).2
  obtain ⟨A,hA,hf⟩ := test_output f hc (f x)
  obtain ⟨F,hF⟩ := cnf_of_clauses A (n:=4*L) (by omega) (by omega) ix pos (fun _ => rfl)
  have desc (z) : z ∈ project pos (solutions F) ↔ ∃ y, r.code y = b ∧ z = word y := by
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨a,ha,rfl⟩ := (solutions_iff F v).mp hv
      exact ⟨a ∘ pos,((same _ _).mp ((hf _).mp ((hF _).mp ⟨a,ha,rfl⟩))).trans ex,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha,he⟩ := (hF y).mpr ((hf y).mpr ((same _ _).mpr (hy.trans ex.symm)))
      refine mem_image.mpr ⟨word a,(solutions_iff F _).mpr ⟨a,ha,rfl⟩,?_⟩
      exact congrArg word he
  have hc' : 2^(u+R) ≤ (project pos (solutions F)).card := by
    refine hb.trans (card_le_card_of_injOn word ?_ word_inj.injOn)
    exact fun y hy => (desc _).mpr ⟨y,(mem_filter.mp hy).2,rfl⟩
  have hd : ∀ d ∈ D, Flat (project pos (solutions F)) d := by
    intro d dh a ha v hv
    obtain ⟨j,hj,rfl⟩ := (desc _).mp ha
    obtain ⟨k,hk,rfl⟩ := (desc _).mp hv
    exact r.agrees j k (hj.trans hk.symm) d dh
  have bi : Binary (project pos (solutions F)) := by
    intro a ha i
    obtain ⟨w,_,rfl⟩ := (desc _).mp ha
    simp [word]
  have fit : need L A.card ≤ L := (Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _).trans hl
  obtain ⟨y,hy,_⟩ := mem_image.mp ((desc (word x)).mpr ⟨x,ex,rfl⟩)
  refine ⟨_,fit,F,⟨y,hy⟩,fun l a net sup => ?_⟩
  simpa only [List.length_map] using gate_bound ob he hr budget
    (net.project pos) (sup.projected pos) bi hd hc'

/- The table and packing choices below follow SatBound and SAT from
Study 008. Only the interface to the final verifier is changed. -/
variable {s : Layout} {g ell u p e h c K D w j N : ℕ}
theorem ready_formula (b : s.Bounds g ell u p e h c K) (ready : ReadySAT s D w j)
    (hp : 0 < N) (hn : s.r*s.r + 3*size s (2*j) D w ≤ 4*N)
    (hl : need N (size s (2*j) D w) ≤ N) :
    ∃ c, need N c ≤ N ∧ ∃ F : Formula (4*N) c, Needs F (ell*u) := by
  letI : NeZero p := ⟨b.ppos.ne'⟩
  letI : NeZero s.l := ⟨b.lpos.ne'⟩
  letI : NeZero K := ⟨b.aux.ne'⟩
  obtain ⟨tags,hs,hb⟩ := hash_header (d:=e) (q:=s.q) (Fin s.r) (Fin p)
    (by simpa using b.sep1) (by simpa using b.sep2) (by simpa using b.bins)
  obtain ⟨names,hn'⟩ := spreading_lists (L:=Fin s.l) (h:=h) (w:=s.w) (δ:=e*e) (k:=s.k)
    (R:=3*s.k) (t:=s.t) (Fin K) s.base s.key_inj s.group
    (by intro j; convert s.group_width j using 1; congr 2) b.dpos b.cpos
    (by simpa using b.mean) (by simpa using b.var) b.hpos (by simpa using b.hle)
    (by simpa only [Fintype.card_fin,Fintype.card_prod] using b.trace)
    b.mass s.wp (by simpa using b.rate) b.fit (by have := b.kpos; omega)
  obtain ⟨P⟩ : Nonempty (Packing s.l s.k s.a (2*j)) :=
    pack_exists (h:=j) (by simpa using ready.many) (by simpa using ready.ins)
      (by simpa using ready.outs)
  obtain ⟨z,hz⟩ := good_batch P b.tmin b.kpos b.kle b.blocks b.rows b.gpos b.gates b.sparse ready.count
  let paths := s.lists names
  let r := (hash_reading tags hb).square.both paths (fun l => matrix_reading (z.data l) b.wide)
  have hd := hash_distance hs
  have ho := assemble (A:=fun l => checks (z.data l)) (grid_distance hd hd) hn' hz
  have hc := report_cost (s:=s) tags hb b.wide paths z ready.input ready.output w
  refine hard_fiber r ho b.epos (by have := b.kpos; omega) b.budget ?_ _ hc ?_ hp ?_ hl
  · simpa only [Layout.cost,Fintype.card_fin,Fintype.card_prod] using b.bits
  · intro x y
    exact (unpack_inj s ready.digits ready.exactness).eq_iff
  · simpa only [Layout.Pos,Fintype.card_prod,Fintype.card_fin,size] using hn

open Study Scales Rate

theorem hard_formula (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (gates c : ℕ), (5*(N:ℝ)+1)^(alpha-ε) ≤ gates ∧ need N c ≤ N ∧
        ∃ F : Formula (4*N) c, Needs F gates := by
  obtain ⟨C,hC⟩ := has_constant
  let γ := max 0 (alpha-ε)
  have hh : γ < alpha := max_lt alpha_pos (by linarith)
  obtain ⟨N₀,hN₀⟩ := Rate.choose_scale (le_max_left _ _) hh (4096*ceilingFactor C^9)
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨r,hp,hr,hg,B,hB,h1,h2,hfit⟩ := hN₀ N hN
  let L := 100*r
  let T := 2^L
  have hr' : 4096 ≤ r := by omega
  have hl : 0 < L := by unfold L; omega
  have hL : 2^51 ≤ L := by unfold L; omega
  have ht : 0 < T := by unfold T; positivity
  let s := param L T hl ht
  have hs := feasible hl ht hL (show T = 2^L from rfl)
  have ready := sat_parameters hl ht hr' (show L = 100*r from rfl) (show T = 2^L from rfl) hC
  have hc := clauses_est hl ht (by omega) (show L = 100*r from rfl) (show T = 2^L from rfl) C
  have hu := packing_space hB hl h1 h2 ((Nat.mul_le_mul_left _ hc).trans hfit)
  obtain ⟨c,hcG,hG⟩ := ready_formula hs ready hp hu.1 hu.2
  refine ⟨ell L T * u L T,c,?_,hcG,hG⟩
  · have he : 256^L ≤ ell L T * u L T := by
      have ht' : 256^L = T^8 := by
        unfold T
        rw [pow_right_comm,show (2:ℕ)^8 = 256 by decide]
      have hlarge : 0 < 2^203*L^13 := by positivity
      rw [ht']
      exact (Nat.le_mul_of_pos_left _ hlarge).trans (le_of_eq (by unfold ell u; ring))
    exact (Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α:=ℝ) N; linarith :
      1 ≤ 5*(N:ℝ)+1) (le_max_right 0 (alpha-ε))).trans (hg.trans (by exact_mod_cast he))

end
end Astra.Share
