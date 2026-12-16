import GateFragments

/-! A layer emits the highest numbered register first. The sum of
widths above a register gives its input offset. The sum below it gives
the shift applied to the root once the layer has finished. -/
namespace Study003.Stacks.Layout.Gate
open Gates Compiler Tape

def cost (f : ℕ → Fragment) (i : ℕ) :=
  ((List.range i).map (fun j => (f j).width)).sum

def above (f : ℕ → Fragment) (m i : ℕ) := cost f m - cost f (i+1)

def route (f : ℕ → Fragment) (m i : ℕ) := (f i).root (above f m i) + cost f i

def bundle (f : ℕ → Fragment) (m : ℕ) :=
  (List.range m).reverse.flatMap (fun i => (f i).items (above f m i))

def tailF (f : ℕ → Fragment) := fun j => f (j+1)

theorem cost_next (f : ℕ → Fragment) (m : ℕ) :
    cost f (m+1) = cost f m + (f m).width := by
  simp [cost,List.range_succ]

theorem cost_head (f : ℕ → Fragment) (m : ℕ) :
    cost f (m+1) = (f 0).width + cost (tailF f) m := by
  simp [cost,List.range_succ_eq_map,Function.comp_def,tailF]

theorem above_head (f : ℕ → Fragment) (m : ℕ) :
    above f (m+1) 0 = cost (tailF f) m := by
  simp [above,cost_head,show cost (tailF f) 0 = 0 by rfl]

theorem above_tail (f : ℕ → Fragment) (m i : ℕ) :
    above f (m+1) (i+1) = above (tailF f) m i := by
  simp only [above,cost_head,Nat.add_sub_add_left]

theorem bundle_head (f : ℕ → Fragment) (m : ℕ) :
    bundle f (m+1) = bundle (tailF f) m ++ (f 0).items (cost (tailF f) m) := by
  rw [bundle,List.range_succ_eq_map,List.reverse_cons,List.flatMap_append,
    List.flatMap_singleton,above_head,← List.map_reverse,List.flatMap_map]
  simp only [bundle,Function.comp_def,above_tail,tailF]

variable {m n : ℕ} {I : Type}

theorem layer_eq (s : Fin m → Witness.Tree I) (w : I → Fin n) (f : ℕ → Fragment)
    (e : ∀ i, fragment (fun x => (w x).val) (s i) = f i.val) :
    let a := layer m s w
    ops a.p = bundle f m ∧
    (ops a.p).length = cost f m ∧
    (∀ i, (a.prev i).val = i.val+cost f m) ∧
    ∀ i, (a.read i).val = route f m i.val := by
  induction m generalizing f with
  | zero => exact ⟨rfl,rfl,fun _ => rfl,fun i => Fin.elim0 i⟩
  | succ m ih =>
    let t := layer m (fun i => s i.succ) w
    obtain ⟨a,b,c,g⟩ := ih (fun i => s i.succ) (tailF f) (fun i => e i.succ)
    have E : fragment (fun x => (w x).val) (s 0) = f 0 := e 0
    have d : (s 0).size = (f 0).width := by rw [← E,frag_width]
    have K (x : I) : ((t.prev ∘ w) x).val = (w x).val+cost (tailF f) m := c _
    obtain ⟨u,v⟩ := frag_eq (s 0) (fun x => (w x).val) _ (t.prev ∘ w) K
    rw [E] at u v
    have l := frag_len (s 0) w (cost (tailF f) m)
    rw [E] at l
    dsimp only [layer]
    refine ⟨?_,?_,?_,?_⟩
    · rw [ops_join,a,u,bundle_head]
    · rw [ops_join,List.length_append,b,u,l,cost_head,Nat.add_comm]
    · intro i
      simp only [Function.comp_apply,prev,d,c,cost_head]
      omega
    · rintro ⟨_|i,hi⟩
      · change ((s 0).build (t.prev ∘ w)).root.val = route f (m+1) 0
        rw [v,route,above_head]
        rfl
      · change (((s 0).build (t.prev ∘ w)).prev (t.read ⟨i,by omega⟩)).val =
          route f (m+1) (i+1)
        rw [prev,d,show (t.read ⟨i,by omega⟩).val = route (tailF f) m i from g _]
        rw [route,route,above_tail,cost_head]
        simp only [tailF]
        omega

#print axioms layer_eq

end Study003.Stacks.Layout.Gate
