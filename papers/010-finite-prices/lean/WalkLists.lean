import MergeViews
namespace Astra.Moment
noncomputable section
open Classical Finset Module Submodule Finite Walk
variable {I J L Z : Type} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype J] [Fintype Z]
    {d R m t h q u e : ℕ}

def Fits {e : ℕ} (y : Fin m → Fin d → L) (p : Fin q → Fin u → Fin m) :=
  ∃ (z : Fin m → Fin d → Fin q) (r : Fin q → L) (v : Fin q × Fin u ↪ Fin e × Fin m),
    (∀ i j, r (z i j) = y i j) ∧ (∀ a, (regions z a).card ≤ u) ∧
      p = route (fun a => (v a).2) Fin.val (regions z)

lemma fits (y : Fin m → Fin d → L) (hu : 0 < u) (room : Fintype.card L + m*d/u ≤ q)
    (pad : q*u ≤ e*m) :
    ∃ p : Fin q → Fin u → Fin m, Fits (e:=e) y p := by
  obtain ⟨z,r,hr,hz⟩ := split_labels y hu room
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin q × Fin u) (β:=Fin e × Fin m)
    (by simpa using pad)
  exact ⟨_,z,r,v,hr,hz,rfl⟩

lemma dense {y : Fin m → Fin d → L} {p : Fin q → Fin u → Fin m} (ok : Fits (e:=e) y p) :
    Dense p (e+d) := by
  obtain ⟨z,r,v,hr,hz,rfl⟩ := ok
  intro c
  have load := sum_le_sum (s:=univ) (fun i _ =>
    route_load (fun a => (v a).2) Fin.val (regions z) i c)
  rw [sum_add_distrib] at load
  rw [add_mul]
  exact load.trans (Nat.add_le_add (pad_load v c) (region_load z c))

lemma wide {y : Fin m → Fin d → L} {p : Fin q → Fin u → Fin m} (ok : Fits (e:=e) y p)
    (le : q ≤ 2*Fintype.card L) (ht : 0 < t) (fit : t*R < h)
    (sam : sampled y R t) : Wide p R h := by
  obtain ⟨z,r,v,hr,hz,rfl⟩ := ok
  refine packed _ y r (by simpa) ?_ ht fit sam
  intro i j
  refine ⟨_,hr i j,?_⟩
  have mem : i ∈ regions z (z i j) := by simp only [regions,mem_filter]; exact ⟨mem_univ _,j,rfl⟩
  have lb : indexAt Fin.val (regions z (z i j)) i < u :=
    (card_lt_card (filter_ssubset.mpr ⟨i,mem,lt_irrefl i.val⟩)).trans_le (hz _)
  let w : Fin u := ⟨_,lb⟩
  refine ⟨w,?_⟩
  have he : ∃ a ∈ regions z (z i j), indexAt Fin.val (regions z (z i j)) a = w.val := ⟨i,mem,rfl⟩
  rw [route,padded,dif_pos he]
  obtain ⟨ha,hv⟩ := he.choose_spec
  change indexAt Fin.val (regions z (z i j)) he.choose = indexAt Fin.val (regions z (z i j)) i at hv
  apply Fin.ext
  exact le_antisymm (le_of_not_gt (fun h => (index_mono mem h).ne hv.symm))
    (le_of_not_gt (fun h => (index_mono ha h).ne hv))

variable {X U P : Type} [Fintype X] [Fintype P] [Fintype U]
    [Nonempty X] [Nonempty P] [Nonempty U] {z p r j : ℕ}

theorem compressed (G : Net X P) (gap : Gap G (1/2^80))
    (frame : X ≃ (Fin d → L) × U)
    (hr : 0 < R) (large : 1024*p ≤ d) (hj : p = 2^j) (rare : 2^160*R ≤ 16^p)
    (len : m ≤ 2^140*z) (test : 4*z ≤ t*R)
    (entropy : 7*(Fintype.card L*(R*R)) + r ≤ z)
    (le : q ≤ 2*Fintype.card L) (ht : 0 < t) (fit : t*R < h)
    (bank : Walk.Path X P m → Fin q → Fin u → Fin m)
    (valid : ∀ x, Fits (e:=e) (tuples G frame x) (bank x)) :
    2^r * (univ.filter fun x => ¬(Dense (bank x) (e+d) ∧ Wide (bank x) R h)).card ≤
      Fintype.card (Walk.Path X P m) := by
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (tuple_tail G gap frame hr large hj rare len test entropy)
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,fun sam =>
    (mem_filter.mp hx).2 ⟨dense (valid x),wide (valid x) le ht fit sam⟩⟩

#print axioms compressed
end
end Astra.Moment
