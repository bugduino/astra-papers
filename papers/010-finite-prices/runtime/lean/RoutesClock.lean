import RankClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α : Type} {Γ : Ctx α} {m q t d l r : α → ℕ}

lemma rankSum {S : ∀ x, Finset (Fin (m x))} (h : LiveSet Γ S)
    (u : Domain Γ (fun x => Fin (m x))) :
    Fast Γ (fun x => ∑ i ∈ S x, i.val) := by
  have he (x : α) : ∑ i ∈ S x, i.val = ∑ i : Fin (m x), if i ∈ S x then i.val else 0 := by
    simp [←sum_filter]
  simp only [he]
  apply u.natSum
  intro β Δ g e i k
  apply ((h e i k).select k (.num 0)).congr
  intro y; by_cases a : i y ∈ S (g y) <;> simp [a]; rfl

lemma paddedTime {S : ∀ x, Finset (Fin (m x))} (h : LiveSet Γ S)
    (u : Domain Γ (fun x => Fin (m x)))
    (base : ∀ x, Fin (m x)) (j : ∀ x, Fin (t x)) (v : Fast Γ (fun x => (base x).val))
    (w : Fast Γ (fun x => (j x).val)) :
    Fast Γ (fun x => (padded (t x) (base x) Fin.val (S x) (j x)).val) := by
  let T (x : α) := (S x).filter fun i => indexAt Fin.val (S x) i = (j x).val
  have d : LiveSet Γ T := by
    intro β Δ g e i k
    have r := (h.extend e).rank (i:=i) (u.extend e) k
    apply ((h e i k).and (r.eq (e.fast w))).iff
    intro y; unfold T; rw [mem_filter]; rfl
  apply (((d.count u).eq (.num 0)).select v (rankSum d u)).congr
  intro x; rw [sorted_entry]; dsimp only [T]
  split <;> rename_i hh <;> simp [hh]

lemma regionTime {z : ∀ x, Fin (m x) → Fin (d x) → Fin (q x)} (i : ∀ x, Fin (q x))
    (dom : Domain Γ (fun x => Fin (d x))) (h : Fast Γ (fun x => (i x).val))
    (k : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g →
      ∀ a : ∀ y, Fin (m (g y)), Fast Δ (fun y => (a y).val) →
      ∀ b : ∀ y, Fin (d (g y)), Fast Δ (fun y => (b y).val) →
        Fast Δ (fun y => (z (g y) (a y) (b y)).val)) :
    LiveSet Γ (fun x => regions (z x) (i x)) := by
  intro β Δ g e a ka
  let R (y : β) := univ.filter (fun j => z (g y) (a y) j = i (g y))
  have p : LiveSet Δ R := by
    intro γ Ξ f w b kb
    apply ((k (e.comp w) (fun u => a (f u)) (w.fast ka) b kb).eq
      (w.fast (e.fast h))).iff
    intro u; simp [R,Fin.ext_iff]
  apply (((p.count (dom.extend e)).eq (.num 0)).not).iff
  intro y; simp [R,regions,←Finset.nonempty_iff_ne_empty,Finset.Nonempty]

lemma keyInject {I J : Type} [Fintype I] [Fintype J] [Radix I] [Radix J]
    (h : Fintype.card I ≤ Fintype.card J) (i : I) :
    Radix.key J (Radix.inject h i) = Radix.key I i :=
  congrArg Fin.val ((Radix.enum J).apply_symm_apply (Fin.castLE h (Radix.enum I i)))

lemma padVal {q t e m : ℕ} (p : q*t ≤ e*m) (i : Fin q) (j : Fin t) :
    (padIndex p (i,j)).2.val = (j.val+t*i.val)%m := by
  have w := (splitPair (padIndex p (i,j))).2
  have r : Radix.key _ (padIndex p (i,j)) = Radix.key _ (i,j) := by
    exact keyInject _ _
  rw [r] at w
  exact w.symm

theorem publicRouteTime {x : ∀ y, Moment.Prefix (m y) (d y) (l y)}
    (ht : ∀ y, 0 < t y) (room : ∀ y, 2^l y + m y*d y/t y ≤ q y)
    (pad : ∀ y, q y*t y ≤ r y*m y)
    (u : Domain Γ (fun y => Fin (m y))) (v : Domain Γ (fun y => Fin (d y)))
    (b : Domain Γ (fun y => Cube (l y))) (w : Fast Γ t)
    (a : Fast Γ (fun y => Radix.key _ (Function.uncurry (Moment.marks (x y)))))
    (i : ∀ y, Fin (q y)) (j : ∀ y, Fin (t y))
    (hi : Fast Γ (fun y => (i y).val)) (hj : Fast Γ (fun y => (j y).val)) :
    Fast Γ (fun y => (publicRoutes (ht y) (room y) (pad y) (x y) (i y) (j y)).val) := by
  have deflt : Fast Γ (fun y => (padIndex (pad y) (i y,j y)).2.val) :=
    ((hj.add (w.mul hi)).mod u.length).congr fun y => (padVal _ _ _).symm
  let z := fun y => labelsOf (ht y) (room y) (x y)
  suffices hh : LiveSet Γ (fun y => regions (z y) (i y)) from
    paddedTime hh u (fun y => (padIndex (pad y) (i y,j y)).2) j deflt hj
  apply regionTime i v hi
  intro β Δ g e c hc k hk
  let f := fun y => Function.uncurry (Moment.marks (x (g y)))
  have cap (y : β) : Fintype.card (Cube (l (g y))) +
      Fintype.card (Fin (m (g y)) × Fin (d (g y))) / t (g y) ≤ q (g y) := by
    simpa only [cube_card,Fintype.card_prod,Fintype.card_fin] using room (g y)
  exact labelTime (f:=f) (i:=fun y => (c y,k y)) (fun y => ht (g y)) cap
    ((u.prod v).extend e) (b.extend e) (e.fast a)
    (combine (a:=c) (b:=k) hc hk (e.fast v.length)) (e.fast w)

#print axioms publicRouteTime
end
end PriceTime
