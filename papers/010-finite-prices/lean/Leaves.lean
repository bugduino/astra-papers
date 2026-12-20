import Adaptive
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I X : Type} {S T : Set X} {K : Space I}
    {l : Tape I X} {f : X → V I} {k ell g R h d : ℕ}

lemma Wire.eq (hf : Wire l f) {x y : X}
    (same : ∀ a ∈ l, a.z x = a.z y) : f x = f y := by
  induction hf with
  | fixed => rfl
  | read ha => exact same _ ha
  | add _ _ h1 h2 => simp [h1,h2]
  | sub _ _ h1 h2 => simp [h1,h2]
  | scale _ _ ih => simp [ih]

/-- A nonlive gate can be ignored in distinguishing realized slopes, even
if it has many possible real intercepts. -/
theorem encode (ord : Ordered l) (S : Set X) :
    ∃ tag : X → Fin (2^count S l),
      ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → ∀ g ∈ l, g.z x = g.z y := by
  induction ord with
  | nil => exact ⟨fun _ => ⟨0,by simp⟩,by simp⟩
  | @next b a _ hf ih =>
    obtain ⟨tag,h⟩ := ih
    by_cases active : Live S a
    · rw [count_append,count_cons,count_nil,if_pos active,zero_add,pow_succ]
      let bit (x : X) : Fin 2 := if a.z x = 0 then 0 else 1
      refine ⟨fun x => finProdFinEquiv (tag x,bit x),fun x hx y hy he g hg => ?_⟩
      obtain ⟨e,z⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
      have same := h x hx y hy e
      rcases List.mem_append.mp hg with inside|last
      · exact same g inside
      obtain rfl := List.mem_singleton.mp last
      have hu := hf.eq same
      unfold bit at z
      split_ifs at z with u v w
      · rw [u,v]
      · contradiction
      · contradiction
      · exact ((g.branch x).resolve_left u).trans (hu.trans ((g.branch y).resolve_left w).symm)
    · rw [count_append,count_cons,count_nil,if_neg active,zero_add,add_zero]
      refine ⟨tag,fun x hx y hy he g hg => ?_⟩
      have same := h x hx y hy he
      rcases List.mem_append.mp hg with inside|last
      · exact same g inside
      obtain rfl := List.mem_singleton.mp last
      rcases inactive active with none|all
      · rw [none x hx,none y hy]
      · rw [all x hx,all y hy,hf.eq same]

lemma output_cover (ord : Ordered l) (hf : Wire l f) (S : Set X) :
    ∃ A : Finset (V I), A.card ≤ 2^count S l ∧ ∀ x ∈ S, f x ∈ A := by
  obtain ⟨tag,ok⟩ := encode ord S
  let val (i : Fin (2^count S l)) : V I :=
    if e : ∃ x ∈ S, tag x = i then f e.choose else 0
  refine ⟨univ.image val,card_image_le.trans (by simp),fun x hx => ?_⟩
  refine mem_image.mpr ⟨tag x,mem_univ _,?_⟩
  have ht : ∃ y ∈ S, tag y = tag x := ⟨x,hx,rfl⟩
  rw [show val (tag x) = _ from dif_pos ht]
  exact hf.eq (ok _ ht.choose_spec.1 x hx ht.choose_spec.2)



/-- On a light leaf there are fewer than 2^g potential answer words. -/
theorem light_count {Y C : Type} [Fintype Y] [Fintype C]
    (word : Y → V I) (inj : Function.Injective word)
    (tapes : C → Tape I X) (outputs : C → X → V I)
    (ord : ∀ c, Ordered (tapes c)) (wf : ∀ c, Wire (tapes c) (outputs c))
    (pack : Y → C) (leaf : C → Set X) (g : ℕ)
    (ok : Y → Prop)
    (matchWord : ∀ y, ok y → ∃ x ∈ leaf (pack y), outputs (pack y) x = word y) :
    (univ.filter fun y => ok y ∧ count (leaf (pack y)) (tapes (pack y)) < g).card ≤
      Fintype.card C * 2^g := by
  choose A ha hb using fun c => output_cover (ord c) (wf c) (leaf c)
  let B := univ.filter fun c => count (leaf c) (tapes c) < g
  let J := univ.filter fun y => ok y ∧ count (leaf (pack y)) (tapes (pack y)) < g
  have sub : J.image word ⊆ B.biUnion A := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    obtain ⟨p,h⟩ := (mem_filter.mp hy).2
    obtain ⟨x,hx,e⟩ := matchWord y p
    exact mem_biUnion.mpr ⟨pack y,mem_filter.mpr ⟨mem_univ _,h⟩,e ▸ hb _ x hx⟩
  rw [← card_image_of_injective J inj]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have step : (∑ c ∈ B,(A c).card) ≤ ∑ _c ∈ B, (2:ℕ)^g :=
    sum_le_sum fun c hc => (ha c).trans (Nat.pow_le_pow_right (by decide) (mem_filter.mp hc).2.le)
  exact step.trans (by simp; exact card_le_univ B)
end
end Astra.Finite
