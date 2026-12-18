import CostBound
namespace Astra.Cert
noncomputable section
open Classical Finset CNF
variable {s : Layout} {g ell u p e h c K D w j N : ℕ}

structure ReadySAT (s : Layout) (D w j : ℕ) : Prop where
  many : s.l ≤ (2*j).choose j
  ins : 2*s.k ≤ 4^j
  outs : s.a ≤ 4^j
  count : s.l ≤ s.t
  input : s.t ≤ 256^D
  output : s.b*(2*s.k) ≤ 256^D
  digits : 9 ≤ w
  exactness : multiplier 256 ^ D * 2^s.v ≤ (2:ℤ)^w

theorem sat_bound (b : s.Bounds g ell u p e h c K) (ready : ReadySAT s D w j)
    (hp : 0 < N) (hn : s.r*s.r + 3*size s (2*j) D w ≤ 4*N)
    (hl : need N (size s (2*j) D w) ≤ N) :
    ∃ f : s.Pos → Fin (5*N+1), Nonempty (HardFace (flagged N) f g ell (3*s.k) u) := by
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
  refine sat_hard r ho b.epos (by have := b.kpos; omega) b.budget ?_ _ hc ?_ hp ?_ hl
  · simpa only [Layout.cost,Fintype.card_fin,Fintype.card_prod] using b.bits
  · intro x y
    exact (unpack_inj s ready.digits ready.exactness).eq_iff
  · simpa only [Layout.Pos,Fintype.card_prod,Fintype.card_fin,size] using hn

#print axioms sat_bound
end
end Astra.Cert
