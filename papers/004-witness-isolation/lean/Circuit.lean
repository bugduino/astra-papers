import Binary

/-! Finite Boolean circuits. A wire denotes its truth table on assignments X.
Only input projections and two constants are free. The gate rule adds one
two-input truth table. Serial composition shares wires, and parallel composition
can duplicate a subcircuit at its full cost. -/
namespace Iso
noncomputable section

abbrev Wire (X : Type) := X → Bool
abbrev Bank (X : Type) := Wire X → Prop
variable {X Y I J : Type}

def single (f : Wire X) : Bank X := fun g => f = g
def both (A B : Bank X) : Bank X := fun g => A g ∨ B g
def ports (x : X → V I) : Bank X := fun g => ∃ i, (fun a => x a i) = g
def pull (A : Bank X) (e : Y → X) : Bank Y := fun g => ∃ f, A f ∧ (fun y => f (e y)) = g
def freeWire (A : Bank X) (f : Wire X) := A f ∨ ∃ b, (fun _ => b) = f
def feeds (A B : Bank X) := ∀ f, B f → freeWire A f

inductive Net {X : Type} : Bank X → ℕ → Bank X → Prop
  | route {A B} : feeds A B → Net A 0 B
  | gate {A} (op : Bool → Bool → Bool) {f g : Wire X} :
      freeWire A f → freeWire A g → Net A 1 (single fun a => op (f a) (g a))
  | join {A B C m n} : Net A m B → Net A n C → Net A (m+n) (both B C)
  | link {A B C m n} : Net A m B → Net B n C → Net A (m+n) C
  | allow {A B m n} : Net A m B → m ≤ n → Net A n B

abbrev Sig (A : Bank X) (n : ℕ) (f : Wire X) := Net A n (single f)
variable {A B C : Bank X} {m n : ℕ} {f g : Wire X}

theorem feeds.refl (A : Bank X) : feeds A A := fun _ h => .inl h
theorem feeds.left (A B : Bank X) : feeds (both A B) A := fun _ h => .inl (.inl h)
theorem feeds.right (A B : Bank X) : feeds (both A B) B := fun _ h => .inl (.inr h)
theorem feeds.trans (h : feeds A B) (k : feeds B C) : feeds A C := by
  intro f hf
  rcases k f hf with hb|hc
  · exact h f hb
  · exact .inr hc

theorem Net.out (h : Net A n B) (k : feeds B C) : Net A n C := h.link (.route k)
theorem Net.pre (h : Net B n C) (k : feeds A B) : Net A n C := by
  simpa only [zero_add] using (Net.route k).link h

theorem Net.useWire (h : Net A n B) (hb : B f) : Sig A n f :=
  h.out (fun _ he => he ▸ Or.inl hb)

theorem wire (hf : A f) : Sig A 0 f := Net.route (fun _ he => he ▸ Or.inl hf)
theorem fixed (A : Bank X) (b : Bool) : Sig A 0 (fun _ => b) :=
  Net.route (fun _ he => Or.inr ⟨b,he⟩)

theorem Net.reindex (h : Net A n B) (e : Y → X) : Net (pull A e) n (pull B e) := by
  induction h with
  | route ha =>
    apply Net.route
    rintro _ ⟨w, hw, rfl⟩
    rcases ha w hw with h|⟨b,rfl⟩
    · exact .inl ⟨w,h,rfl⟩
    · exact .inr ⟨b,rfl⟩
  | @gate A op f g hf hg =>
    have hp {v : Wire X} (hv : freeWire A v) : freeWire (pull A e) (fun y => v (e y)) := by
      rcases hv with h|⟨b,rfl⟩
      · exact .inl ⟨v,h,rfl⟩
      · exact .inr ⟨b,rfl⟩
    apply (Net.gate op (hp hf) (hp hg)).out
    rintro _ ⟨u,h,rfl⟩
    exact .inl (congrArg (fun w : Wire X => fun y => w (e y)) h)
  | join _ _ ih ik =>
    apply (ih.join ik).out
    rintro _ ⟨w,hw,rfl⟩
    exact .inl (Or.imp (fun h => ⟨w,h,rfl⟩) (fun h => ⟨w,h,rfl⟩) hw)
  | link _ _ ih ik => exact ih.link ik
  | allow _ hn ih => exact ih.allow hn

theorem Net.subst {D : Bank Y} (h : Net A n B) (e : Y → X)
    (k : ∀ f, A f → freeWire D (fun y => f (e y))) :
    Net D n (pull B e) :=
  (h.reindex e).pre (by rintro _ ⟨f,hf,rfl⟩; exact k f hf)

theorem Sig.subst {D : Bank Y} (h : Sig A n f) (e : Y → X)
    (k : ∀ v, A v → freeWire D (fun y => v (e y))) : Sig D n (fun y => f (e y)) :=
  (Net.subst h e k).useWire ⟨f,rfl,rfl⟩

theorem Sig.two (hf : Sig A m f) (hg : Sig A n g) (op : Bool → Bool → Bool) :
    Sig A (m+n+1) (fun x => op (f x) (g x)) :=
  (hf.join hg).link (.gate op (.inl (.inl rfl)) (.inl (.inr rfl)))

theorem Sig.neg (hf : Sig A m f) : Sig A (m+1) (fun x => !(f x)) :=
  hf.two (fixed A false) (fun b _ => !b)

theorem Sig.mux {k : ℕ} {h : Wire X} (hf : Sig A m f) (hg : Sig A n g) (hh : Sig A k h) :
    Sig A (m+m+n+k+4) (fun x => if f x then g x else h x) := by
  have he : (fun x => if f x then g x else h x) =
      fun x => (f x && g x) || (!(f x) && h x) := by
    funext x; cases f x <;> simp
  rw [he]
  exact ((hf.two hg and).two (hf.neg.two hh and) or).allow (by omega)

theorem collect {P : I → Bank X} (s : Finset I)
    (build : ∀ i, Net A n (P i)) : Net A (s.card * n) (fun f => ∃ i ∈ s, P i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,zero_mul]; exact .route (by simp [feeds])
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_not_mem ha,add_mul,one_mul]
    apply (ih.join (build a)).out
    rintro w ⟨i,hi,h⟩
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact .inl (.inr h)
    · exact .inl (.inl ⟨i,hs,h⟩)

theorem parallel [Fintype I] {x : X → V I}
    (h : ∀ i, Sig A n (fun a => x a i)) :
    Net A (Fintype.card I * n) (ports x) := by
  have hh := collect (P:=fun i => single (fun a => x a i)) Finset.univ h
  rw [Finset.card_univ] at hh
  apply hh.out
  rintro _ ⟨i,rfl⟩
  exact .inl ⟨i,Finset.mem_univ _,rfl⟩

/-- Composition with a shared state. Original wires may be retained. -/
theorem Net.keep (h : Net A n B) : Net A n (both B A) :=
  h.join (.route (feeds.refl A))

end
end Iso
