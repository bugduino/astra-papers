import SeedClock

namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

variable {α β : Type} {Γ : Ctx α} {a : α → ℕ}
def put (Γ : Ctx α) (f : β → α) (v : β → ℕ) : Ctx β :=
  ⟨fun z => Γ.size (f z), fun z => v z :: Γ.args (f z)⟩
lemma Small.put (h : Small Γ a) (f : β → α) (v : β → ℕ) :
    Small (PriceTime.put Γ f v) (fun z => a (f z)) := by
  obtain ⟨p,hp,w⟩ := h
  exact ⟨p,hp,fun z => w (f z)⟩
lemma Fast.put (h : Fast Γ a) (f : β → α) (v : β → ℕ) :
    Fast (PriceTime.put Γ f v) (fun z => a (f z)) := by
  obtain ⟨p,hp,c,w⟩ := h
  exact ⟨.tail p,fun z => hp (f z),(Small.num 1).add (c.put f v),w.put f v⟩

lemma decodeKey {X : Type} [Fintype X] [Radix X] (live : Nonempty X) (z : Fair X) :
    Radix.key X (decode live (Radix.enum X).symm z) = z.val % Fintype.card X := by
  let y : Fin (Fintype.card X) := ⟨_,Nat.mod_lt z.val Fintype.card_pos⟩
  change (Radix.enum X ((Radix.enum X).symm y)).val = y.val
  rw [Equiv.apply_symm_apply]

abbrev Toss (X : α → Type) [∀ x, Fintype (X x)] := (x : α) × Fair (X x)
def coins (Γ : Ctx α) (X : α → Type) [∀ x, Fintype (X x)] : Ctx (Toss X) :=
  put Γ Sigma.fst (fun z => z.2.val)

/-- The input lists contain no auxiliary parameter, permutation or search advice.
    The seeded call prepends only the fair random word. -/
structure Tickets (Γ : Ctx α) (X : α → Type) [∀ x, Fintype (X x)] [∀ x, Radix (X x)] : Prop where
  count : Fast Γ (fun x => Fintype.card (X x))
  bits : Fast Γ (fun x => bitsFor (X x))
  read : ∀ live : ∀ x, Nonempty (X x), Fast (coins Γ X)
    (fun z => Radix.key _ (decode (live z.1) (Radix.enum (X z.1)).symm z.2))

theorem ticket {X : α → Type} [∀ x, Fintype (X x)] [∀ x, Radix (X x)]
    (h : Fast Γ (fun x => Fintype.card (X x))) : Tickets Γ X := by
  refine ⟨h,h.log.add (.num 1),?_⟩
  intro live
  have v : Fast (coins Γ X) (fun z => z.2.val) := by
    refine Fast.arg 0 (fun _ => rfl) ?_
    have s : Small (coins Γ X) (fun z => bitsFor (X z.1)) :=
      h.bits.put Sigma.fst (fun z : Toss X => z.2.val)
    exact (s.add (.num 1)).mono fun z => width_le z.2.isLt.le
  exact (v.mod (h.put Sigma.fst (fun z : Toss X => z.2.val))).congr
    fun z => (decodeKey (live z.1) z.2).symm

def pair (n b : α → ℕ) : Ctx α := ⟨fun x => n x + b x,fun x => [n x,b x]⟩
theorem pairFast (n b : α → ℕ) :
    Fast (pair n b) n ∧ Small (pair n b) n ∧ Fast (pair n b) b ∧ Small (pair n b) b := by
  have u : Small (pair n b) n := (Small.size _).mono fun _ => Nat.le_add_right ..
  have v : Small (pair n b) b := (Small.size _).mono fun _ => Nat.le_add_left ..
  exact ⟨Fast.arg 0 (fun _ => rfl) u.widths,u,Fast.arg 1 (fun _ => rfl) v.widths,v⟩

structure TableJob where
  n : ℕ
  b : ℕ
  large : 4096*Cubic.M 0 ≤ n

abbrev tableIn := pair TableJob.n TableJob.b
abbrev trials (x : TableJob) := Cubic.Trials (Cubic.index x.n) x.n x.b
abbrev sims (x : TableJob) := Fixed.Sims (Cubic.index x.n) x.n x.b

theorem tableTickets : Tickets tableIn trials := by
  obtain ⟨hn,sn,hb,sb⟩ := pairFast TableJob.n TableJob.b
  have fit (x : TableJob) := (Cubic.index_spec x.large).1
  apply ticket
  exact ((hn.table sn).cCount sn.table hn sn hb sb fit).congr
    fun x => (cLaw _ _ _ (fit x)).symm

theorem localTickets : Tickets tableIn sims := by
  obtain ⟨hn,sn,hb,sb⟩ := pairFast TableJob.n TableJob.b
  have fit (x : TableJob) : Fixed.fit (Cubic.index x.n) x.n := (Cubic.index_spec x.large).1
  apply ticket
  exact ((hn.table sn).fCount sn.table (hn.tw' hb) (sn.tw' sb)
    (sn.mono fun x => (Fixed.room (fit x)).2.1)).congr fun x => (fLaw _ _ _ (fit x)).symm

structure SatJob where
  l : ℕ
  b : ℕ
  fits : Packed.Fits Packed.constant l (Packed.index Packed.constant l)
  room : Fixed.factor l*Fixed.dist (Fixed.index l) ≤ l

def SatJob.n (x : SatJob) := 5*x.l+1
abbrev satIn := pair SatJob.n SatJob.b
abbrev seeds (x : SatJob) :=
  Packed.Seeds (Packed.index Packed.constant x.l) (Fixed.index x.l) x.l x.b

theorem satTickets : Tickets satIn seeds := by
  obtain ⟨hn,sn,hb,sb⟩ := pairFast SatJob.n SatJob.b
  have hl : Fast satIn SatJob.l := ((hn.sub (.num 1)).div (.num 5)).congr
    fun x => by unfold SatJob.n; omega
  have sl : Small satIn SatJob.l := sn.mono fun x => by unfold SatJob.n; omega
  apply ticket
  exact ((hl.sat sl Packed.constant).pCount (sl.sat _) (hl.depth sl) sl.depth hl sl hb sb
    SatJob.fits SatJob.room).congr fun x => (pLaw _ _ _ _).symm

#print axioms tableTickets
#print axioms localTickets
#print axioms satTickets
end
end PriceTime
