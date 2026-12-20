import Models
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I P C D : Type} [Fintype I] [Fintype J] [Fintype P] [Fintype D]
    {T d H M : ℕ}

lemma Integral.add {x y : V J} (a : Integral x) (b : Integral y) : Integral (x+y) := by
  intro i
  obtain ⟨s,u⟩ := a i
  obtain ⟨t,v⟩ := b i
  exact ⟨s+t,by simp [u,v]⟩

lemma Integral.scale {x : V J} (a : Integral x) (n : ℕ) : Integral ((n:ℝ) • x) := by
  intro i
  obtain ⟨s,u⟩ := a i
  exact ⟨n*s,by simp [u]⟩

lemma Integral.sum {E : Type} {x : E → V J} (a : ∀ i, Integral (x i)) (s : Finset E) :
    Integral (∑ i ∈ s, x i) := by
  intro j
  choose v hv using fun i => a i j
  exact ⟨∑ i ∈ s, v i,by simp [sum_apply,hv]⟩

lemma Integral.extended {p : I → J} {x : V I} (a : Integral x) : Integral (extend p x) := by
  intro j
  choose v hv using a
  exact ⟨∑ i, if p i = j then v i else 0,by simp [extend,hv]⟩

lemma Integral.drawn {x : V J} (a : Integral x)
    {R : D → V J} (b : ∀ j, Integral (R j)) (t : D → Fin M) : Integral (draw x R t) := by
  have v := a.add (Integral.sum (fun i => (b i).scale (t i).val) univ)
  simpa only [draw,show x + ∑ i, ((t i).val:ℝ) • R i = draw x R t
    by ext; simp [draw,sum_apply]] using v

lemma Integral.lock (q : P → J) (bits : C → P → Bool) (M) (c) :
    Integral (lockPrice q bits M c) := by
  apply Integral.scale
  apply Integral.extended
  intro i
  exact ⟨if bits c i then 1 else -1,by simp [signs]⟩

theorem Scheme.integral_point (L : Scheme I J D C) (pin : ∀ c, Integral (L.pin c))
    (z : Sample I D T d) : Integral (point L z) := by
  rcases z with ⟨⟨a,y⟩,b,e,w⟩
  have hc := (pin (L.report y)).drawn (report_integral L.ix L.integral) b
  have sh (i) : Integral (shift L.ix e a (y ∘ a) i) := by
    have eq : amplitude e i = ((level T i + (e i).val : ℕ):ℝ) := by simp [amplitude]
    rw [shift,eq]
    exact (direction_integral L.ix (a i) (y (a i)) ()).scale _
  have tip : Integral (fun i => 4*(T:ℝ)*sign (y i)) := by
    intro i
    exact ⟨(4:ℤ)*T*(if y i then 1 else -1),by simp [sign]⟩
  exact ((hc.add (Integral.sum sh _)).add tip.extended).drawn (unit_integral L.ix) w

theorem Scheme.size_point (L : Scheme I J D C)
    (hh : ∀ i j, |L.H i j| ≤ H) (hp : 0 < T)
    {q : P → J} {bits : C → P → Bool} (inj : Function.Injective q)
    (pin : L.pin = lockPrice q bits M) (z : Sample I D T d) (i : J) :
    |point L z i| ≤ ((M + rad (Fintype.card D) H T d : ℕ):ℝ) := by
  have he := extent L hh hp z i
  have hb : |L.pin (L.report z.1.2) i| ≤ M := by
    rw [pin]
    by_cases mem : ∃ t, q t = i
    · obtain ⟨t,rfl⟩ := mem
      simp [lockPrice,extend,inj.eq_iff,signs]
      split <;> simp
    · push_neg at mem
      simp [lockPrice,extend,mem]
  rw [Nat.cast_add]
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp he).1,(abs_le.mp hb).1],
    by linarith [(abs_le.mp he).2,(abs_le.mp hb).2]⟩)

end
end Astra.Finite
