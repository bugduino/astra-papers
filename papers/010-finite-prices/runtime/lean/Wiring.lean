import MapTime
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
variable {β : Type} {Δ : Ctx β} {g : β → α}
 {I J K L : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (J x)] [∀ x, Radix (K x)] [∀ x, Radix (L x)]
 {n m : α → ℕ}
open Astra.Build

lemma MapT.fst (d : Fit Γ J) : MapT Γ (fun x => @Prod.fst (I x) (J x)) :=
  fun _ _ _ e i h => (Fast.parts (v:=i) h (e.fast d.len)).1
lemma MapT.snd (d : Fit Γ J) : MapT Γ (fun x => @Prod.snd (I x) (J x)) :=
  fun _ _ _ e i h => (Fast.parts (v:=i) h (e.fast d.len)).2
lemma MapT.pair {v : ∀ x,I x → J x} {u : ∀ x,I x → K x}
    (d : Fit Γ K) (h : MapT Γ v) (p : MapT Γ u) :
    MapT Γ (fun x j => (v x j,u x j)) :=
  fun _ _ _ e i t => combine (a:=fun y => v _ (i y)) (b:=fun y => u _ (i y))
    (h e i t) (p e i t) (e.fast d.len)
lemma MapT.table [∀ x,Fintype (I x)] {v : ∀ x,I x → J x}
    (h : MapT Γ v) (d : Fit Γ I) (s : Fast Γ (fun x => Radix.size (J x))) :
    KeyT Γ v := by
  apply (d.len.eq (.num 0)).branch
  · apply (Fast.num 0).congr
    intro x; rw [sumCode]
    have hn := x.property
    rw [rsize] at hn
    letI := Fintype.card_eq_zero_iff.mp hn
    rw [sum_of_isEmpty]
  · have e := Ext.only Γ (fun x => Radix.size (I x) ≠ 0)
    have t : Domain _ (fun x : {x // Radix.size (I x) ≠ 0} => I x.val) :=
      ⟨e.fast d.len,e.small d.bd,fun x => Nat.pos_of_ne_zero x.property⟩
    exact t.tabulate (fun x => v x.val) (e.fast s) (fun a => h (e.comp a))
lemma MapT.read {v : ∀ x,I x → J x} (d : Fit Γ I) (s : Fast Γ (fun x => Radix.size (J x)))
    (h : KeyT Γ v) : MapT Γ v :=
  fun _ _ g e i k => Fast.entry (v:=fun y => v (g y)) (i:=i) (e.fast h) k
    (e.fast d.len) (e.small d.bd) (e.fast s)


variable {X : α → Type} {f : ∀ x,X x → Build.BitVec (I x)}
 {b : ∀ x,X x → Build.BitVec (J x)} {c : ∀ x,X x → Build.BitVec (K x)}
 {v : ∀ x,Block (f x) (b x) (n x)}

def gates {X I J : Type} {f : X → Build.BitVec I} {b : X → Build.BitVec J} {n : ℕ}
    (v : Block f b n) (i : Fin n × Fin 3) := v.clauses i.1 i.2
structure Wired (Γ : Ctx α) {X I J : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (J x)]
    {n : α → ℕ} {f : ∀ x,X x → Build.BitVec (I x)} {b : ∀ x,X x → Build.BitVec (J x)}
    (v : ∀ x,Block (f x) (b x) (n x)) : Prop where
  read : MapT Γ (fun x => (v x).read)
  gate : MapT Γ (fun x => gates (v x))

namespace Wired
theorem extn (p : Wired Γ v) (e : Ext Γ Δ g) :
    Wired Δ (fun y => v (g y)) := ⟨p.read.extn e,p.gate.extn e⟩
lemma same (p : Wired Γ v) {a : ∀ x,X x → Build.BitVec (I x)}
    {t : ∀ x,X x → Build.BitVec (J x)}
    {h : ∀ x z, a x z = f x z} {q : ∀ x z, b x z = t x z} :
    Wired Γ (fun x => (v x).same (h x) (q x)) := ⟨p.read,p.gate⟩
lemma post (p : Wired Γ v) {t : ∀ x,K x → J x} (u : MapT Γ t) :
    Wired Γ (fun x => (v x).post (t x)) := ⟨p.read.comp u,p.gate⟩
lemma keep (p : Wired Γ v) (d : Fit Γ I) :
    Wired Γ (fun x => (v x).keep) := ⟨MapT.join d MapT.left p.read,p.gate⟩
lemma select {t : ∀ x,J x → I x} (u : MapT Γ t) :
    Wired Γ (fun x => Block.select (t x) (f x)) := by
  refine ⟨MapT.left.comp u,?_⟩
  intro β Δ g e i h
  exact (Fast.num 0).congr fun y => Fin.elim0 (i y).1

lemma renamed {T W : α → Type} [∀ x, Radix (T x)] [∀ x, Radix (W x)]
    {a : ∀ x,T x → W x} {q : ∀ x,K x → Clause (T x)}
    (t : Fit Γ T) (w : Fit Γ W) (p : MapT Γ a)
    (u : MapT Γ (fun x (i : K x × Fin 3) => q x i.1 i.2)) :
    MapT Γ (fun x (i : K x × Fin 3) => rename (a x) (q x i.1) i.2) :=
  MapT.pair w ((MapT.fst t).comp u) (p.comp ((MapT.snd t).comp u))
lemma inputs (p : Wired Γ v) {t : ∀ x,I x → K x} (u : MapT Γ t)
    (d : Fit Γ I) (s : Fit Γ K) (z : Fit Γ (fun x => Fin (n x)))
    {h : ∀ x y, c x y ∘ t x = f x y} :
    Wired Γ (fun x => (v x).inputs (c x) (t x) (h x)) := by
  have a := MapT.map (K:=fun x => Fin (n x)) d s u MapT.idn
  exact ⟨a.comp p.read,renamed (q:=fun x => (v x).clauses) (d.sum z) (s.sum z) a p.gate⟩
end Wired

end
end PriceTime
