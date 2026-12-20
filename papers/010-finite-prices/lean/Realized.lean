import FinalBox
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I D C : Type} [Fintype I] [Fintype J] [Fintype C]
  {l : Tape (Option J) (V J)} {T d k ell g R h : ℕ}

def totalLarge (m d c g k ell h : ℕ) :=
  (m:ℝ)^d * ((c:ℝ)*2^d*2^g) + 2^m * (2^(k/ell) * (m-(h:ℝ)/2)^d)

abbrev Play (I : Type) (d : ℕ) := (Fin d → I) × (I → Bool)

theorem realized [Fintype D]
    (ix : I → J) (hi : Function.Injective ix)
    (report : (I → Bool) → C) (H : D → V I)
    (far : Apart (nullspace H) h) (rob : Robust (nullspace H) g ell R h)
    (cost : ell * R ≤ g) (hn : 0 < g) (p : 0 < ell) (size : h ≤ Fintype.card I)
    (ord : Ordered l) (budget : l.length ≤ k)
    (f : Family J) (wf : Wire l f) (hp : 0 < T)
    (center : C → V J) (e : Amps T d) (w : I → Fin T)
    (ok : Play I d → Prop)
    (root : ∀ a y, ok (a,y) → Clean l (reportRows ix H) (U T d 0) (center (report y)))
    (steps : ∀ a y, ok (a,y) → ∀ j, Clean l (direction ix (a j) (sign (y (a j))))
      (scale T j) (testAt ix center e a (y ∘ a) (report y) j))
    (gate : ∀ a y, ok (a,y) →
       part ix f (query ix center e a y (report y) w) = word y) :
    ntrue ok ≤ totalLarge (Fintype.card I) d (Fintype.card C) g k ell h := by
  let leaf := regularLeaf (l:=l) ix H center (testAt ix center e) sign (U T d 0) (scale T)
  have past := regular_path (l:=l) report ix H center (testAt ix center e)
    (test_causal ix center e) sign sign_ne (U T d 0) (scale T)
  have out : ∀ a y, ok (a,y) → ∃ x ∈ leaf a (label report a y), part ix f x = word y := by
    intro a y good
    have hh := boxes hp ix hi center e a y (report y) w
    exact ⟨_,⟨⟨root _ _ good,hh.1⟩,fun j => ⟨steps _ _ good j,hh.2 j⟩⟩,gate _ _ good⟩
  have t := rare far rob cost hn p size word word_inj _ (ord.part ix)
    (by simpa using budget : (l.map (crop ix)).length ≤ k)
    _ (wf.part ix) (label report) leaf past ok out
  simpa [totalLarge,Fintype.card_fun] using t

end
end Astra.Finite
