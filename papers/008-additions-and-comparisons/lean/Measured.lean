import Work
namespace Astra
noncomputable section
open Classical Finset

/-- Costed finite scans. A tick is an innermost iteration. Tabulate the
array once and use its entries by index. The final reduction (sum, count,
conjunction, disjunction) may be streamed over the computed entries. -/
structure Sweep (A : Type) where
  out : A
  ticks : ℕ

namespace Sweep
variable {A B I : Type} [Fintype I] {s : Layout}
def map (f : A → B) (x : Sweep A) : Sweep B := ⟨f x.out,x.ticks⟩
def pair (x : Sweep A) (y : Sweep B) : Sweep (A × B) :=
  ⟨(x.out,y.out),x.ticks+y.ticks⟩
def bind (x : Sweep A) (f : A → Sweep B) : Sweep B :=
  ⟨(f x.out).out,x.ticks+(f x.out).ticks⟩
def one (a : A) : Sweep A := ⟨a,1⟩
def collect (f : I → Sweep A) : Sweep (I → A) :=
  ⟨fun i => (f i).out,∑ i, (f i).ticks⟩
def existsAt (f : I → Sweep Prop) : Sweep Prop :=
  map (fun v => ∃ i, v i) (collect f)
def allAt (f : I → Sweep Prop) : Sweep Prop :=
  map (fun v => ∀ i, v i) (collect f)

def route (s : Layout) (y : s.Names) (x : s.Pos → Bool) (l : Fin s.l) (j : Fin s.t) :=
  let named := fun a => existsAt (fun v => one (y (s.group a) v = l))
  let candidate := fun i =>
    map (fun r => r.1 ∧ (univ.filter fun a => r.2 a ∧ s.key a < s.key i).card = j.val)
      (pair (named i) (collect named))
  map (fun f => decide ((∃ i, f i ∧ x i = true) ∨ ((∀ i, ¬ f i) ∧ x s.base = true)))
    (collect candidate)

lemma route_out (y : s.Names) (x : s.Pos → Bool) (l : Fin s.l) (j : Fin s.t) :
    (route s y x l j).out = x (s.lists y l j) := by
  have he (i : s.Pos) : (∃ v, y (s.group i) v = l) ↔ i ∈ places s.group y l := by simp [places]
  have hf (i : s.Pos) :
      (univ.filter fun a => (∃ v, y (s.group a) v = l) ∧ s.key a < s.key i) =
      ((places s.group y l).filter fun a => s.key a < s.key i) := by
    ext a
    simp [places]
  apply Bool.eq_iff_iff.mpr
  rw [← Layout.slot_spec]
  simp only [route,existsAt,one,collect,pair,map,decide_eq_true_eq,hf,Layout.slot,indexAt]
  simp only [he]

def axis (s : Layout) (u : s.Tags) (x : Fin s.r → Bool) :=
  collect (fun a : Fin 4 × Fin s.q =>
    map (fun v => truncate 9 (univ.filter v).card)
      (collect fun i => one (u i a.1 = a.2 ∧ x i = true)))

def dense (s : Layout) (z : s.Data) (x : Fin s.l → Fin s.t → Bool) :=
  collect fun l => collect fun a : Fin s.b × Fin s.a =>
    map (fun v => truncate s.v (∑ j, (if x l j then 1 else 0) * ∑ i, v j i))
      (collect fun j => collect fun i => one (raw z a i j))

def reports (s : Layout) (H : s.Header) (x : s.Pos → Bool) :=
  pair (pair (collect fun i => axis s H.1 (fun j => x (i,j)))
    (collect fun j => axis s H.1 (fun i => x (i,j))))
    (bind (collect fun l => collect (route s H.2.1 x l)) (dense s H.2.2))

theorem reports_out (H : s.Header) (x : s.Pos → Bool) :
    (reports s H x).out = s.report H x := by
  simp only [reports,pair,axis,dense,map,collect,one,bind,route_out]
  rfl

theorem reports_ticks (H : s.Header) (x : s.Pos → Bool) :
    (reports s H x).ticks ≤ 2*s.scans := by
  simp only [reports,pair,axis,dense,map,collect,one,bind,route,existsAt,
    sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Layout.scans_eq]
  have hr := s.rp
  have hh : s.l*s.t*s.r^2*s.d ≤ s.l*s.t*s.r^4*s.d := by gcongr <;> omega
  nlinarith only [hh,show 0 ≤ s.r*(4*s.q*s.r) by omega,
    show 0 ≤ s.l*s.b*s.a*s.t*s.k by omega]

#print axioms reports_out
#print axioms reports_ticks
end Sweep
end
end Astra
