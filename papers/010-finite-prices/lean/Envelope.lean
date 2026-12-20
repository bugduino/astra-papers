import Boxes
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J : Type} [Fintype J] {a b f g : Family J} {n : ℕ}

structure Upper (n : ℕ) (f : Family J) : Prop where
  reg : Regular n f
  top : ∀ x y, value (f x) y ≤ value (f y) y

lemma Upper.up (u : Upper n f) : Upper (n+1) f := ⟨u.reg.up (by omega),u.top⟩
lemma Upper.plus (u : Upper n f) (v : Upper n g) : Upper (n+1) (f+g) := by
  refine ⟨u.reg.plus v.reg,fun x y => ?_⟩
  simp only [Pi.add_apply,value_add]
  exact add_le_add (u.top x y) (v.top x y)

lemma Upper.higher (u : Upper n f) (v : Upper n g) : Upper n (chooseL f g) := by
  refine ⟨u.reg.higher v.reg,fun x y => ?_⟩
  rw [choose_value]
  unfold chooseL
  split
  · exact le_max_of_le_right (v.top x y)
  · exact le_max_of_le_left (u.top x y)

lemma Upper.unique (u : Upper n f) {x y} (e : grad (f x) = grad (f y)) : f x = f y := by
  have he (j) : f x (some j) = f y (some j) := congrFun e j
  funext j
  cases j with
  | some i => exact he i
  | none =>
    have h := u.top x y
    have r := u.top y x
    simp only [value,he,add_le_add_iff_right] at h r
    exact le_antisymm h r

lemma Regular.bound (reg : Regular n f) (x) (i : J) : |f x (some i)| ≤ 2^n := by
  let e : V J := fun j => if i = j then 1 else 0
  have h : Within e 0 1 := by intro j; simp [e]; split <;> norm_num
  have b := (reg.2 e 0 1 (by norm_num) h).2 x
  simpa [e,value,mul_ite] using b

abbrev Sig (J : Type) (n : ℕ) := J → Fin (2^(n+2))

lemma Upper.code (u : Upper n f) :
    ∃ c : V J → Sig J n, ∀ x y, c x = c y → f x = f y := by
  choose z hz using u.reg.1
  have lim (x : V J) (i) : -(2:ℤ)^n ≤ z x i ∧ z x i ≤ 2^n := by
    have he := u.reg.bound x i
    rw [hz] at he
    exact_mod_cast abs_le.mp he
  let c (x : V J) (i) : Fin (2^(n+2)) :=
    ⟨(z x i + 2^n).toNat,by
      have hp : (0:ℤ) < 2^n := by positivity
      have lt : z x i + 2^n < (2:ℤ)^(n+2) := by rw [pow_add]; linarith [(lim x i).2]
      have hm : 0 ≤ z x i + 2^n := by linarith [(lim x i).1]
      exact (Int.toNat_lt hm).mpr (by exact_mod_cast lt)⟩
  refine ⟨c,fun x y eq => u.unique ?_⟩
  funext j
  have e := congrArg Fin.val (congrFun eq j)
  dsimp only [c] at e
  have := lim x j
  have := lim y j
  change f x (some j) = f y (some j)
  rw [hz,hz,show z x j = z y j by omega]

def Split (n : ℕ) (f : Family J) :=
  ∃ a b : Family J, Upper n a ∧ Upper n b ∧ f = a-b

def bitsNeeded (J : Type) [Fintype J] (n : ℕ) := 2*((n+2)*Fintype.card J)
lemma Split.small (u : Split n f) : Small (bitsNeeded J n) f := by
  obtain ⟨a,b,ha,hb,rfl⟩ := u
  obtain ⟨c,hc⟩ := ha.code
  obtain ⟨d,hd⟩ := hb.code
  let t (x : V J) := (c x,d x)
  let r := Function.invFun t
  let B := univ.image fun z => (a-b) (r z)
  refine ⟨B,card_image_le.trans ?_,fun x => mem_image.mpr ⟨t x,mem_univ _,?_⟩,?_⟩
  · simp only [card_univ,Fintype.card_prod,Sig,Fintype.card_fun,Fintype.card_fin,
      bitsNeeded,two_mul,pow_add,pow_mul]
    exact le_rfl
  · have eq : t (r (t x)) = t x := Function.invFun_eq ⟨x,rfl⟩
    exact congrArg₂ (· - ·) (hc _ _ (congrArg Prod.fst eq)) (hd _ _ (congrArg Prod.snd eq))
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact (ha.reg.minus hb.reg).1 _

lemma Split.plus (u : Split n f) (v : Split n g) : Split (n+1) (f+g) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := u
  obtain ⟨x,y,hx,hy,rfl⟩ := v
  exact ⟨_,_,ha.plus hx,hb.plus hy,by abel⟩

lemma Split.minus (u : Split n f) (v : Split n g) : Split (n+1) (f-g) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := u
  obtain ⟨x,y,hx,hy,rfl⟩ := v
  exact ⟨_,_,ha.plus hy,hb.plus hx,by abel⟩

lemma Split.maximum (u : Split n f) (v : Split n g) : Split (n+1) (chooseL f g) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := u
  obtain ⟨x,y,hx,hy,rfl⟩ := v
  refine ⟨_,_,(ha.plus hy).higher (hx.plus hb),hb.plus hy,?_⟩
  funext p
  simp only [Pi.sub_apply,chooseL,Pi.add_apply,value_sub,value_add]
  split_ifs <;> first | (exfalso; linarith) | abel

end
end Astra.Finite
