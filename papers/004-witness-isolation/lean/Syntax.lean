import Question

/-! A concrete circuit format. References address constants, literal
parameter slots, witness inputs and earlier gate numbers. Out-of-range
references read zero. Every instruction has an arbitrary binary truth table. -/
namespace Iso.Description
noncomputable section
variable {P I : Type} {L : ℕ}

abbrev Input (P I : Type) := V P × V I
abbrev Ref (P I : Type) (L : ℕ) := Bool ⊕ P ⊕ I ⊕ Fin L
abbrev Inst (P I : Type) (L : ℕ) := Ref P I L × Ref P I L × (Bool → Bool → Bool)
abbrev Store (P I : Type) := List (Wire (Input P I))

def fetch (s : Store P I) : Ref P I L → Wire (Input P I)
  | .inl b => fun _ => b
  | .inr (.inl p) => fun x => x.1 p
  | .inr (.inr (.inl i)) => fun x => x.2 i
  | .inr (.inr (.inr j)) => s[j.val]?.getD (fun _ => false)

def write (s : Store P I) (a : Inst P I L) :=
  s ++ [fun x => a.2.2 (fetch s a.1 x) (fetch s a.2.1 x)]

def Covers (s : Store P I) (A : Bank (Input P I)) :=
  ∀ f, A f → freeWire (reads P I) f ∨ f ∈ s

theorem Covers.free {s : Store P I} {A : Bank (Input P I)} (h : Covers s A)
    {f} (hf : freeWire A f) : freeWire (reads P I) f ∨ f ∈ s := by
  rcases hf with ha|hb
  · exact h f ha
  · exact .inl (.inr hb)

theorem read_exists {s : Store P I} {f} (hs : s.length ≤ L)
    (h : freeWire (reads P I) f ∨ f ∈ s) : ∃ i : Ref P I L, fetch s i = f := by
  rcases h with ((⟨j,rfl⟩|⟨j,rfl⟩)|⟨b,rfl⟩)|hm
  · exact ⟨.inr (.inl j),rfl⟩
  · exact ⟨.inr (.inr (.inl j)),rfl⟩
  · exact ⟨.inl b,rfl⟩
  · obtain ⟨j,hj,hf⟩ := List.getElem_of_mem hm
    refine ⟨.inr (.inr (.inr ⟨j,hj.trans_le hs⟩)),?_⟩
    simp [fetch,hj,hf]

theorem extends_store (s : Store P I) (l : List (Inst P I L)) :
    ∃ t, l.foldl write s = s ++ t := by
  induction l generalizing s with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨t,ht⟩ := ih (write s a)
    rw [List.foldl_cons,ht,write,List.append_assoc]
    exact ⟨_,rfl⟩

theorem store_length (s : Store P I) (l : List (Inst P I L)) :
    (l.foldl write s).length = s.length + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons,ih,write]; simp; omega

theorem Covers.later {s : Store P I} {A : Bank (Input P I)} (h : Covers s A)
    (l : List (Inst P I L)) : Covers (l.foldl write s) A := by
  obtain ⟨t,ht⟩ := extends_store s l
  rw [ht]
  intro f hf
  exact Or.imp_right (fun hs => List.mem_append.mpr (.inl hs)) (h f hf)

theorem compile {A B : Bank (Input P I)} {n : ℕ} (h : Net A n B) (s : Store P I)
    (cap : s.length + n ≤ L) (init : Covers s A) :
    ∃ l : List (Inst P I L), l.length ≤ n ∧ Covers (l.foldl write s) B := by
  induction h generalizing s with
  | route hr => exact ⟨[],le_rfl,fun f hf => init.free (hr f hf)⟩
  | @gate A op f g hf hg =>
    obtain ⟨i,hi⟩ := read_exists (L:=L) (by omega) (init.free hf)
    obtain ⟨j,hj⟩ := read_exists (L:=L) (by omega) (init.free hg)
    refine ⟨[(i,j,op)],le_rfl,?_⟩
    rintro u he
    change (fun x => op (f x) (g x)) = u at he
    subst u
    exact .inr (by simp [write,hi,hj])
  | @join A B C m n _ _ ih ik =>
    obtain ⟨l,hl,hb⟩ := ih s (by omega) init
    obtain ⟨r,hr,hc⟩ := ik _ (by rw [store_length]; omega) (init.later l)
    refine ⟨l++r,by rw [List.length_append]; omega,?_⟩
    rw [List.foldl_append]
    exact fun f hf => Or.elim hf (hb.later r f) (hc f)
  | @link A B C m n _ _ ih ik =>
    obtain ⟨l,hl,hb⟩ := ih s (by omega) init
    obtain ⟨r,hr,hc⟩ := ik _ (by rw [store_length]; omega) hb
    exact ⟨l++r,by rw [List.length_append]; omega,by rw [List.foldl_append]; exact hc⟩
  | allow _ hn ih =>
    obtain ⟨l,hl,hh⟩ := ih s (by omega) init
    exact ⟨l,hl.trans hn,hh⟩

structure Program (P I : Type) (L : ℕ) where
  gates : List (Inst P I L)
  bound : gates.length ≤ L
  out : Ref P I L

def eval (g : Program P I L) := fetch (g.gates.foldl write []) g.out

theorem realize {f : Input P I → Bool} (h : Sig (reads P I) L f) :
    ∃ g : Program P I L, eval g = f := by
  obtain ⟨l,hl,hf⟩ := compile (L:=L) h [] (by simp) (fun _ hw => .inl (.inl hw))
  obtain ⟨o,ho⟩ := read_exists (L:=L) (by rw [store_length];simpa) (hf f rfl)
  exact ⟨⟨l,hl,o⟩,ho⟩

end
end Iso.Description
