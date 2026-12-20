import WindowBad
namespace Astra.Finite.Interval
noncomputable section
open Classical Finset Lex
variable {I X : Type} [Fintype I] [Nonempty I] {K : Space I}
    {l : Ledger I} {q : List (V I)} {k ell g R h d b n : ℕ}
variable {E : Finset (V I)} {f : Fn I} {u : Angles I} {D : Type} [Fintype D]
variable (H : D → V I) (flat : ∀ j, Flat E (H j)) (hb : Binary E) (hs : Supports E f)
    (ok : Legal l) (wire : Wire l u) (near : Near f u)
    (space : 2^(d*n+g+R*n) ≤ E.card)

include flat hb hs ok wire near space in
lemma late (a : Stream I n d) :
    Rate (fun w : E => count (rest (check H) a (code w)) l < g) (1/2^(R*n)) := by
  let leaf := fun v : Stream Bool n d => Lex.below (check H ++ sweep d n a v)
  have h := light_count (fun w : E => w.val) Subtype.val_injective (fun _ => l)
    (fun _ => u) (fun _ => ok.1) (fun _ => wire)
    (fun w => report (code w) a) leaf g (fun _ => True)
    (fun w _ => match_code hs near H flat hb w a)
  have card : Fintype.card (Stream Bool n d) = 2^(d*n) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_bool,pow_mul]
  have z : ((univ.filter fun w : E => count (rest (check H) a (code w)) l < g).card) *
      2^(R*n) ≤ E.card := by
    rw [card] at h
    simp only [true_and] at h
    refine (Nat.mul_le_mul_right (2^(R*n)) h).trans ?_
    rw [←pow_add,←pow_add]; exact space
  rw [Rate,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),Fintype.card_coe,ntrue_card]
  have hr := Nat.cast_le (α:=ℝ) |>.mpr z
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hr
  convert hr using 5

def few (l : Ledger I) (n d g : ℕ) (H : D → V I)
    (z : Stream I n d × E) :=
  2 * wins l g d (code z.2) n (check H) z.1 < n ∨
    2 * (count (Lex.below (check H)) l - count (rest (check H) z.1 (code z.2)) l) < g*n

include flat hb hs ok wire near space in
theorem blocks (p : Plan (nullspace H) ell g R h d) :
    Rate (few (E:=E) l n d g H) (2/2^(R*n)) := by
  let P := fun z : Stream I n d × E => count (rest (check H) z.1 (code z.2)) l < g
  let Q := fun z : Stream I n d × E => n ≤ 2*misses l g d (code z.2) n (check H) z.1
  have a : Rate P (1/2^(R*n)) := by_left (fun x => late H flat hb hs ok wire near space x)
  have b : Rate Q (1/2^(R*n)) :=
    by_right (fun y => miss_rate p ok (code y) n (locked ok H))

  refine (Rate.union (P:=few (E:=E) l n d g H) ?_ a b).grow (by apply le_of_eq; ring)
  intro z hz
  by_contra! hbad
  unfold P Q at hbad
  obtain ⟨eq,le⟩ := account n (check H) z.1 (code z.2) (le_of_not_gt hbad.1)
  have hwin : n ≤ 2*wins l g d (code z.2) n (check H) z.1 := by omega
  have hv := Nat.mul_le_mul_left g hwin
  rw [mul_left_comm g 2] at hv
  unfold few at hz
  omega

#print axioms blocks
end
end Astra.Finite.Interval
