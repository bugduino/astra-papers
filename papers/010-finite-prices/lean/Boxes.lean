import Separation
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J D : Type} [Fintype J] [Fintype D]
    {l : Tape (Option J) (V J)} {n k M : ℕ}

def Small (k : ℕ) (u : Family J) :=
  ∃ B : Finset (Line J), B.card ≤ 2^k ∧ (∀ x, u x ∈ B) ∧ ∀ v ∈ B, Integral (grad v)

lemma capped (ord : Ordered l) (reg : ∀ t ∈ l, Regular n t.z) (len : l.length ≤ k) :
    ∀ t ∈ l, Small k t.z := fun t ht => integral_cover ord (.read ht) (reg t ht) len

def Clean (l : Tape (Option J) (V J)) (H : D → V J) (s : ℝ) (q : V J) :=
  ∀ a ∈ l, ∀ x, Within x q s → ¬moves H (a.z x) (a.z q)

lemma local_failure [DecidableEq D] {u : Family J} (cover : Small k u) (r : Regular n u)
    (p : V J) (H : D → V J) (hH : ∀ i, Integral (H i)) (hp : 0 < M)
    {s : ℝ} (hs : 0 ≤ s) :
    ntrue (fun a : D → Fin M => ∃ x, Within x (draw p H a) s ∧
        moves H (u x) (u (draw p H a))) ≤
      (2:ℝ)^k * (2^k * (Fintype.card (D → Fin M) * ((2*(2^(n+1)*s)+1)/M))) := by
  obtain ⟨B,hB,inc,integral⟩ := cover
  have b : (B.card:ℝ) ≤ 2^k := by exact_mod_cast hB
  let P (v t : Line J) (a : D → Fin M) :=
    moves H v t ∧ |value v (draw p H a)-value t (draw p H a)| ≤ 2^(n+1)*s
  let A := (Fintype.card (D → Fin M) : ℝ) * ((2*(2^(n+1)*s)+1)/M)
  have bd (v) (hv : v ∈ B) :
      ntrue (fun a => ∃ t ∈ B, P v t a) ≤ 2^k*A :=
    (union_count B (P v) (fun _ h => h)
      (fun t ht => affine_slice p H hH hp (integral _ hv) (integral _ ht)
        (by positivity : 0 ≤ (2:ℝ)^(n+1)*s))).trans
      (mul_le_mul_of_nonneg_right b (by positivity))
  refine (union_count B (fun v a => ∃ t ∈ B, P v t a) ?_ bd).trans
    (mul_le_mul_of_nonneg_right b (by unfold A; positivity))
  rintro a ⟨x,hx,mv⟩
  exact ⟨_,inc x,_,inc (draw p H a),mv,close_center r hs hx⟩

def boxError (n k M : ℕ) (s : ℝ) :=
  (2:ℝ)^k*2^k*2^k*((2*(2^(n+1)*s)+1)/M)

theorem clean_count [DecidableEq D] (sm : ∀ t ∈ l, Small k t.z) (reg : ∀ t ∈ l, Regular n t.z) (len : l.length ≤ 2^k)
    (p : V J) (H : D → V J) (hH : ∀ i, Integral (H i)) (hp : 0 < M)
    {s : ℝ} (hs : 0 ≤ s) :
    ntrue (fun a : D → Fin M => ¬Clean l H s (draw p H a)) ≤
      Fintype.card (D → Fin M) * boxError n k M s := by
  have b : (l.toFinset.card:ℝ) ≤ 2^k := by exact_mod_cast l.toFinset_card_le.trans len
  let E := (2:ℝ)^k * (2^k * (Fintype.card (D → Fin M) * ((2*(2^(n+1)*s)+1)/M)))
  have hb (t) (ht : t ∈ l.toFinset) :
      ntrue (fun a : D → Fin M => ∃ x, Within x (draw p H a) s ∧
        moves H (t.z x) (t.z (draw p H a))) ≤ E := by
    have hh := List.mem_toFinset.mp ht
    exact local_failure (sm _ hh) (reg _ hh) _ _ hH hp hs
  refine (union_count l.toFinset _ ?_ hb).trans
    ((mul_le_mul_of_nonneg_right b (by unfold E; positivity : 0 ≤ E)).trans ?_)
  · intro a e
    unfold Clean at e
    push_neg at e
    obtain ⟨t,ht,u,hu,h⟩ := e
    exact ⟨t,List.mem_toFinset.mpr ht,u,hu,h⟩
  · unfold E boxError
    exact le_of_eq (by ring)

def liftWord (v : V J) : Line J := fun j => Option.elim j 0 v
omit [Fintype J] in
@[simp] lemma lift_grad (v : V J) : grad (liftWord v) = v := rfl
@[simp] lemma lift_value (v : V J) (p : V J) : value (liftWord v) p = form v p := by
  simp [liftWord,value,form]

theorem false_match [DecidableEq D] {F : Finset (V J)} {r : Fn J} {a : Family J} {v : V J}
    (hb : Binary F) (hv : v ∈ F) {h : Fn J} (hs : Supports F h)
    (cover : Small k a) (tr : Tracks n r a)
    (p : V J) (H : D → V J) (hH : ∀ i, Integral (H i)) (hp : 0 < M)
    {K E : ℝ} (hk : 1 ≤ K) (ep : 0 ≤ E) (err : 2^n+lg K+lg F.card ≤ E) :
    ntrue (fun z : D → Fin M => let x := draw p H z
      Success F r K x ∧ h x = form v x ∧ moves H (a x) (liftWord v)) ≤
      2^k * (Fintype.card (D → Fin M) * ((2*E+1)/M)) := by
  obtain ⟨B,hB,inc,integral⟩ := cover
  have bi : Integral (grad (liftWord v)) := by
    intro j
    rcases hb v hv j with e|e
    · exact ⟨0,by simp [e]⟩
    · exact ⟨1,by simp [e]⟩
  let P (u : Line J) (z : D → Fin M) :=
    moves H u (liftWord v) ∧ |value u (draw p H z)-value (liftWord v) (draw p H z)| ≤ E
  have b : (B.card:ℝ) ≤ 2^k := by exact_mod_cast hB
  refine (union_count B P ?_ (fun u hu => affine_slice p H hH hp (integral _ hu) bi ep)).trans
    (mul_le_mul_of_nonneg_right b (by positivity))
  rintro z ⟨ok,e,mv⟩
  refine ⟨_,inc _,mv,?_⟩
  rw [lift_value,← e]
  exact (success_line hb hs hk ok tr).trans err
end
end Astra.Finite
