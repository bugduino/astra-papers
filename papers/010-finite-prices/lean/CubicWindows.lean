import Removal
namespace Astra.Finite.Cubic
noncomputable section
open Classical Finset Lex Interval
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 2048
variable {i N : ℕ}

def span (i : ℕ) := 2^140 * R i
def windows (i : ℕ) := 2^450 * v i^2
lemma lengths (i : ℕ) : span i * windows i = steps i ∧
    8 * steps i = M i ∧ R i * windows i = 2^457*v i^3 := by
  unfold span R windows M steps
  constructor
  · ring
  constructor <;> ring

lemma room_windows (i : ℕ) : steps i + g i + R i*windows i ≤ M i/2 := by
  have ha := (lengths i).2.2
  have hs : g i ≤ steps i := by
    have hu := (Nat.pow_le_pow_right (vp i) (by decide : 2 ≤ 3))

    have hh : E i ≤ v i := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul_right (v i) hh
    rw [←pow_two] at hm
    unfold g R steps; rw [mul_left_comm]; omega
  rw [ha]
  unfold M steps at *; omega

lemma ready (cfg : Setup i) :
    ∃ x : X i, Plan (nullspace (cfg.data x).rows) (E i) (g i) (R i) (Fixed.dist i) (span i) := by
  obtain ⟨x,hx⟩ := falls (many i) (cfg.exceptions.grow (by gcongr; norm_num))
  have ok := of_not_not hx
  refine ⟨x,ok.1,ok.2,rfl,(limits i).block,(limits i).price,(limits i).size,?_⟩
  rw [Fintype.card_fin,dist]
  unfold M span; ring_nf; omega

private lemma extract {C W : Type} [Fintype W] (f : (W → Bool) → C) (z : C) (x) (hx : x ∈ univ.filter (fun a => f a = z)) : f x = z := (mem_filter.mp hx).2


lemma find_face {W P J D U : Type} [Fintype W] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] {H m : ℕ} {F : Finset (V J)}
  (A : Data W P D H) (b : FiberMap W J U (P → Bool) F A.report)
  (hb : Binary F) (cap : Fintype.card (P → Bool)*2^(m+0) ≤ 2^Fintype.card W) :
  ∃ (B : Finset (V J)) (t : V J) (ix : W → J), let E := project ix B
    Face F B t ∧ Binary E ∧ 2^m ≤ E.card ∧ (∀ j, Flat E (A.rows j)) := by
  obtain ⟨z,hz⟩ := big_fiber A.report cap
  let G := pinned F b.q (b.bits z)
  let E := project b.ix G
  have size : 2^(m) ≤ E.card := by
    refine hz.trans (card_le_card_of_injOn word ?_ word_inj.injOn)
    intro x hx
    have hh := (b.hit x _).mpr ⟨x,rfl,rfl⟩
    rw [(extract A.report z _ hx)] at hh
    exact hh
  obtain ⟨v,hv⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le size)
  obtain ⟨w,hw,_⟩ := mem_image.mp hv
  have face := pin_face hb (show G.Nonempty from ⟨w,hw⟩)
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le hz)
  have he (v) (hv : v ∈ E) (j) : form v (A.rows j) = form (word y) (A.rows j) := by
    have hx : v ∈ project b.ix (pinned F b.q (b.bits (A.report y))) := by
      rw [(extract A.report z _ hy)]; exact hv
    obtain ⟨u,hu,rfl⟩ := (b.hit y _).mp hx
    exact A.agrees _ _ hu j
  have flat (j) : Flat E (A.rows j) :=
    fun a ha b hb => (he a ha j).trans (he b hb j).symm
  exact ⟨G,_,b.ix,face,hb.projected face.sub b.ix,size,flat⟩

lemma select_face {W P J D U : Type} [Fintype W] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] {H m ell g R h d : ℕ} {F : Finset (V J)}
  (A : Data W P D H) (b : FiberMap W J U (P → Bool) F A.report)
  (hb : Binary F) (room : Fintype.card P + m ≤ Fintype.card W)
  (plan : Plan (nullspace A.rows) ell g R h d) :
  ∃ (B : Finset (V J)) (t : V J) (ix : W → J) (z : D → V W), let E := project ix B
    Face F B t ∧ Binary E ∧ 2^m ≤ E.card ∧ (∀ j, Flat E (z j)) ∧ Plan (nullspace z) ell g R h d := by

  have cap : Fintype.card (P → Bool)*2^(m+0) ≤ 2^Fintype.card W := by
    rw [report_size,←pow_add,add_zero]
    exact Nat.pow_le_pow_right (by decide) room
  obtain ⟨B,t,ix,face,binary,card,flat⟩ := find_face (m:=m) A b hb cap
  exact ⟨B,t,ix,A.rows,face,binary,card,flat,plan⟩

lemma half_room (i : ℕ) : Fintype.card (P i)+M i/2 ≤ Fintype.card (I i) := by
  rw [Fintype.card_fin]; have := report i; omega
theorem prepared (cfg : Setup i) (fit : 4096*M i ≤ N) :
    ∃ (B : Finset (V (J i N))) (t : V (J i N)) (ix : I i → J i N) (H : D i → V (I i)),
      let F := project ix B
      Face (cfg.family fit) B t ∧ Binary F ∧ 2^(M i/2) ≤ F.card ∧
      (∀ j, Flat F (H j)) ∧ Plan (nullspace H) (E i) (g i) (R i) (Fixed.dist i) (span i) := by
  obtain ⟨x,hx⟩ := ready cfg
  exact select_face (m:=M i/2) (cfg.data x) (cfg.ports fit x)
    (tagged_binary cfg.data cfg.tag (extra fit)) (half_room i) hx
#print axioms prepared
end
end Astra.Finite.Cubic
