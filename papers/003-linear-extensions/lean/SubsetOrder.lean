import SubsetCounts

/-! Apply the subset recursion to the unmarked and marked counts
on the same vertex set used by the order comparison. -/
namespace Study003.Orders.Delete.Network
noncomputable section
open Classical Finset
variable {A : Type} [DecidableEq A] (G : Network A)

def factor (S : Finset A) (v : A) :=
  (G.size S-1).factorial / (G.size (S.erase v)).factorial

theorem total (f : Finset A → ℕ) (base : f ∅ = 1)
    (step : ∀ s ⊆ G.upper, s.Nonempty →
      f s = ∑ v ∈ s, f (s.erase v) * G.factor s v) :
    f G.upper = count G.edge (G.vertices G.upper) := by
  let T := fun _ _ : A => False
  have ok (s : Finset A) : closedSet T s := by simp [closedSet,T]
  have H := G.unique T (by simp [upperOrder,T]) f base (fun s _ h => (h (ok s)).elim)
    (fun s hs ne _ => step s hs ne) (Subset.refl _)
  have he : G.relation T = G.edge := by funext a b; simp [relation,T]
  rwa [weight,if_pos (ok _),he] at H

def required (p q : A) (a b : A) := a = p ∧ b = q

omit [DecidableEq A] in
theorem allowed (p q : A) (s : Finset A) :
    closedSet (required p q) s ↔ (q ∈ s → p ∈ s) := by
  constructor
  · exact fun h hq => h q hq p ⟨rfl,rfl⟩
  · rintro h b hb a ⟨rfl,rfl⟩
    exact h hb

theorem marked {p q : A} (hp : p ∈ G.upper) (hq : q ∈ G.upper) (ne : p ≠ q)
    (f : Finset A → ℕ) (base : f ∅ = 1)
    (bad : ∀ s ⊆ G.upper, q ∈ s → p ∉ s → f s = 0)
    (step : ∀ s ⊆ G.upper, s.Nonempty → (q ∈ s → p ∈ s) →
      f s = ∑ v ∈ s, f (s.erase v) * G.factor s v) :
    f G.upper = beforeCount (restrict G.edge (G.vertices G.upper))
      ⟨p,G.included hp⟩ ⟨q,G.included hq⟩ := by
  have ht : G.upperOrder (required p q) := by
    rintro a b ⟨rfl,rfl⟩
    exact ⟨hp,hq,ne⟩
  have H := G.unique _ ht f base (fun s hs h =>
    bad s hs (by by_contra he; exact h ((allowed p q s).mpr (fun u => (he u).elim)))
      (fun he => h ((allowed p q s).mpr (fun _ => he))))
    (fun s hs u k => step s hs u ((allowed p q s).mp k)) (Subset.refl _)
  rw [weight,if_pos ((allowed p q _).mpr (fun _ => hp)),count] at H
  have E : restrict (G.relation (required p q)) (G.vertices G.upper) =
      requireBefore (restrict G.edge (G.vertices G.upper)) ⟨p,G.included hp⟩
        ⟨q,G.included hq⟩ := by
    funext a b
    simp [requireBefore,restrict,relation,required,Subtype.ext_iff]
  rw [H,E,← required_count,Fintype.card_coe]

#print axioms total
#print axioms marked

end

end Study003.Orders.Delete.Network
