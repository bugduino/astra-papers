import ReductionInput
namespace PriceTime.Extension
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Cubic.index Cubic.canonical
variable {α : Type} {Γ : Ctx α}

def prefixBits (x : Instance) : Bits (size x) :=
  CNF.encode x.F (fits x.n x.c).1 (fits x.n x.c).2

def widen (l : Instance → ℕ) (u : ∀ x, x.n ≤ 4*l x) (x : Instance) : CNF.Formula (4*l x) x.c :=
  fun i j => ((x.F i j).1,Fin.castLE (u x) (x.F i j).2)

theorem literals (l : Instance → ℕ) (u : ∀ x, x.n ≤ 4*l x) : Literals cfg (widen l u) := by
  obtain ⟨a,b,c,d⟩ := nums
  have h : Fast cfg input := Fast.arg 0 (fun _ => rfl)
    (((data.2.put id input).add (.num 1)).mono fun x => width_le (inputFits x).le)
  have f : Fast cfg (fun x => Radix.size (CNF.Lit x.n)) := (Fast.num 2).mul a
  have g : Fast cfg (fun x => Radix.size (Fin 3 → CNF.Lit x.n)) :=
    (f.pow 3).congr fun x => (arrSize (Fin 3) (CNF.Lit x.n)).symm
  intro β Δ r e i ki j kj
  have u := Fast.entry (v:=fun y => (r y).F) (i:=i) (e.fast h) ki (e.fast c) (e.small d) (e.fast g)
  have v := Fast.entry (v:=fun y => (r y).F (i y)) (i:=j) u kj (.num 3) (.num 3) (e.fast f)
  exact Fast.parts (v:=fun y => (r y).F (i y) (j y)) v (e.fast a)

lemma recode {n c l : ℕ} (f : CNF.Formula n c) (u : n ≤ 4*l) (h : CNF.need l c ≤ l) :
    CNF.encode (fun i j => ((f i j).1,Fin.castLE u (f i j).2)) le_rfl h =
    CNF.encode f u h := rfl

theorem anyPrefix (l : Instance → ℕ) (u : ∀ x, x.n ≤ 4*l x)
    (v : ∀ x, CNF.need (l x) x.c ≤ l x)
    (d : Domain cfg (fun x => Fin (l x))) :
    PriceTime.Read cfg (fun x => CNF.encode x.F (u x) (v x)) := by
  have c : Domain cfg (fun x => Fin x.c) := ⟨nums.2.2.1,nums.2.2.2,Instance.hc⟩
  have r := writeFormula (l:=l) (F:=widen l u) d c v (literals l u)
  have e : (fun x => CNF.encode (widen l u x) le_rfl (v x)) = (fun x => CNF.encode x.F (u x) (v x)) :=
    funext fun x => recode x.F (u x) (v x)
  rw [←e]
  exact r

theorem prefixTime : PriceTime.Read cfg prefixBits :=
  anyPrefix size (fun x => (fits x.n x.c).1) (fun x => (fits x.n x.c).2) layout.m
#print axioms prefixTime
end
end PriceTime.Extension
