import Emitter

/-! Exact correspondence with the finite addresses in Allocation. -/
namespace Study003.Emit
open Study003.Graph
open Study003.Graph.Alloc
open Study003.Link (Block)
variable {ι : Type}

/-- Translating the finite upper type to tagged output names erases only
the range proofs on the indices. -/
def wire (bs : List (Block ι)) : U bs → Name ι
  | .inl (.inl i,b) => (.var i,b)
  | .inl (.inr (.inl i),b) => (.aux i.val,b)
  | .inl (.inr (.inr i),b) => (.path i.val,b)
  | .inr (j,b) => (.cut j.val,b)

theorem wire_inj (bs : List (Block ι)) : Function.Injective (wire bs) := by
  rintro (⟨i|i|i,b⟩|⟨i,b⟩) (⟨j|j|j,c⟩|⟨j,c⟩) <;>
    simp [wire,Fin.ext_iff]

def Ticket.decode (bs : List (Block ι)) : Ticket ι → Cmd (U bs) ι
  | .entry j i => .entry (cut bs j false) (cut bs j true) i
  | .clause j a l => .aux (cut bs j false) (cut bs j true) (aux bs a) l.atoms

theorem plan_eq (bs xs : List (Block ι)) (j a : ℕ) :
    (plan j a (xs.map erase)).map (Ticket.decode bs) =
      (assign bs j a xs).flatMap Job.commands := by
  induction xs generalizing j a with
  | nil => rfl
  | cons b xs ih =>
    rw [List.map_cons, plan, List.map_append, ih, assign, List.flatMap_cons]
    obtain ⟨r,q,row⟩ := b
    cases row <;> rfl

theorem decode_plan (bs : List (Block ι)) :
    (plan 0 0 (bs.map erase)).map (Ticket.decode bs) = commands bs := plan_eq bs bs 0 0

def Ticket.safe (bs : List (Block ι)) : Ticket ι → Prop
  | .entry j _ => j < bs.length
  | .clause j a _ => j < bs.length ∧ a < aCount bs

theorem plan_safe (bs xs : List (Block ι)) (j a : ℕ) (hj : j + xs.length ≤ bs.length)
    (ha : a + aCount xs ≤ aCount bs) :
    ∀ t ∈ plan j a (xs.map erase), Ticket.safe bs t := by
  induction xs generalizing j a with
  | nil => simp [plan]
  | cons b xs ih =>
    have he : aCount (b :: xs) = auxLen b + aCount xs := rfl
    rw [he] at ha
    rw [List.length_cons] at hj
    rw [List.map_cons, plan, List.forall_mem_append]
    have hu : (erase b).used = auxLen b := by
      obtain ⟨r,q,row⟩ := b
      cases row <;> rfl
    refine ⟨?_,ih _ _ (by omega) (by omega)⟩
    obtain ⟨r,q,row⟩ := b
    cases row <;> simp [erase,Row.expand,Ticket.safe,auxLen] at ha ⊢ <;> omega

theorem cost_eq (bs : List (Block ι)) (ts : List (Ticket ι)) :
    (ts.map Ticket.steps).sum = 2 * ts.length + auxCount (ts.map (Ticket.decode bs)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [List.map_cons, List.sum_cons, Ticket.steps, Ticket.decode, auxCount,
      List.length_cons] <;> omega

theorem plan_length (bs : List (Block ι)) :
    ((plan 0 0 (bs.map erase)).map Ticket.steps).sum = pCount bs := by
  have he := congrArg List.length (decode_plan bs)
  rw [List.length_map] at he
  rw [cost_eq bs,decode_plan,he,commands_path]

theorem last_eq (p : ℕ) (ts : List (Ticket ι)) :
    lastIndex p ts = p + (ts.map Ticket.steps).sum + 1 := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    rw [lastIndex,ih,List.map_cons,List.sum_cons,Nat.add_assoc p]

theorem wire_path (bs : List (Block ι)) (n : ℕ) (hn : n < pCount bs + 2) :
    wire bs ∘ path bs n = track n := by
  rw [path,dif_pos hn]
  rfl

theorem wire_cut (bs : List (Block ι)) (j : ℕ) (hj : j < bs.length) (b : Bool) :
    wire bs (cut bs j b) = (.cut j,b) := by
  rw [cut,dif_pos hj]
  rfl

theorem wire_aux (bs : List (Block ι)) (k : ℕ) (hk : k < aCount bs) :
    wire bs ∘ aux bs k = slot (.aux k) := by
  rw [aux,dif_pos hk]
  rfl

def rename {α β : Type} (f : α → β) (rs : Rows α) : Rows β := rs.map (List.map f)

theorem rename_append {α β : Type} (f : α → β) (a b : Rows α) :
    rename f (a ++ b) = rename f a ++ rename f b := List.map_append

theorem rename_links {α β : Type} (f : α → β) (A B C : Ports α) (m : Mode α) :
    rename f (links A B C m) =
      links (f ∘ A) (f ∘ B) (f ∘ C) (match m with
        | .L r => .L (f r)
        | .R q => .R (f q)
        | .D => .D) := by
  cases m <;> rfl

theorem rename_six {α β : Type} (f : α → β) (A B : Ports α) (p : Bool) (r q : α) :
    rename f (sixRows A B p r q) = sixRows (f ∘ A) (f ∘ B) p (f r) (f q) := rfl

theorem rename_extras (bs : List (Block ι)) (ts : List (Ticket ι))
    (h : ∀ t ∈ ts, Ticket.safe bs t) :
    rename (wire bs) (extras (T bs) (ts.map (Ticket.decode bs))) =
      ts.flatMap Ticket.literalRows := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.forall_mem_cons.mp h
    cases t with
    | entry j i => exact ih hs
    | clause j a xs =>
      rw [List.map_cons, Ticket.decode, extras, rename_append, ih hs, List.flatMap_cons,
        Ticket.literalRows]
      congr 1
      unfold occurrences
      generalize xs.atoms = lits
      induction lits with
      | nil => rfl
      | cons x rest ih =>
        rw [List.flatMap_cons, List.flatMap_cons, rename_append, ih, rename_six,
          wire_cut _ _ ht.1, wire_cut _ _ ht.1, wire_aux _ _ ht.2]
        rfl

theorem rename_path (bs : List (Block ι)) (s : ι) (ts : List (Ticket ι)) (p : ℕ)
    (h : ∀ t ∈ ts, Ticket.safe bs t) (hp : p + (ts.map Ticket.steps).sum = pCount bs) :
    rename (wire bs) (route (path bs p)
      (arcs (T bs) s (P bs) (Z bs) p (ts.map (Ticket.decode bs)))) = pathPart s p ts := by
  induction ts generalizing p with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at hp
    rw [List.map_nil,arcs,route,route,rename_append,rename_links,pathPart]
    rw [Z,wire_path _ _ (by omega),wire_path _ _ (by omega),hp]
    exact List.append_nil _
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.sum_cons] at hp
    cases t with
    | entry j i =>
      rw [Ticket.steps] at hp
      have he := ih (p+2) hs (by omega)
      simp only [List.map_cons, Ticket.decode, arcs, route, rename_append, rename_links,
        P, pathPart, Ticket.linkRows, Ticket.steps]
      rw [he, wire_path _ _ (by omega), wire_path _ _ (by omega), wire_path _ _ (by omega),
        wire_cut _ _ ht, wire_cut _ _ ht,List.append_assoc]
      rfl
    | clause j a xs =>
      rw [Ticket.steps] at hp
      have he := ih (p+3) hs (by omega)
      simp only [List.map_cons, Ticket.decode, arcs, route, rename_append, rename_links,
        P, pathPart, Ticket.linkRows, Ticket.steps]
      rw [he, wire_path _ _ (by omega),wire_path _ _ (by omega),wire_path _ _ (by omega),
        wire_path _ _ (by omega),wire_aux _ _ ht.2,wire_cut _ _ ht.1,wire_cut _ _ ht.1]
      simp only [List.append_assoc]

theorem emit_exact (bs : List (Block ι)) (s : ι) :
    emit s (bs.map erase) =
      ⟨wire bs (Z bs false),wire bs (Z bs true),rename (wire bs) (graph bs s)⟩ := by
  let ts := plan 0 0 (bs.map erase)
  have ht : ∀ t ∈ ts, Ticket.safe bs t := plan_safe bs bs 0 0 (by omega) (by omega)
  have hp : 0 + (ts.map Ticket.steps).sum = pCount bs := by rw [Nat.zero_add]; exact plan_length bs
  have he := rename_path bs s ts 0 ht hp
  have hx := rename_extras bs ts ht
  have hc : ts.map (Ticket.decode bs) = commands bs := decode_plan bs
  rw [hc] at he hx
  have hz : wire bs ∘ Z bs = track (pCount bs + 1) := wire_path _ _ (by omega)
  have hs : wire bs ∘ S bs = track 0 := wire_path _ _ (by omega)
  have hn : lastIndex 0 ts = pCount bs + 1 := by rw [last_eq,hp]
  change Output.mk (.path (lastIndex 0 ts),false) (.path (lastIndex 0 ts),true)
    ([[((.path 0 : Tag ι),true)]] ++ pathPart s 0 ts ++ ts.flatMap Ticket.literalRows) =
      Output.mk _ _ (rename _ (pathRows (S bs)
        (arcs (T bs) s (P bs) (Z bs) 0 (commands bs)) ++ extras (T bs) (commands bs)))
  rw [hn, rename_append,hx, ← he]
  have h₀ : wire bs (Z bs false) = ((.path (pCount bs+1) : Tag ι),false) := congrFun hz false
  have h₁ : wire bs (Z bs true) = ((.path (pCount bs+1) : Tag ι),true) := congrFun hz true
  have hstart : wire bs (S bs true) = ((.path 0 : Tag ι),true) := congrFun hs true
  rw [h₀,h₁,pathRows]
  simp only [rename,List.map_cons,List.map_nil,hstart]
  rfl

theorem emit_length (bs : List (Block ι)) (s : ι) :
    (emit s (bs.map erase)).rows.length = (graph bs s).length := by
  rw [emit_exact]
  exact List.length_map _

/-- Row indices are kept unchanged. This certifies both directions of adjacency,
including equal neighbor lists at different lower indices. -/
theorem emit_adjacent (bs : List (Block ι)) (s : ι) (i : Fin (graph bs s).length)
    (u : U bs) :
    wire bs u ∈ (emit s (bs.map erase)).rows.get (Fin.cast (emit_length bs s).symm i) ↔
      Rel (graph bs s) i u := by
  have he (j : Fin (emit s (bs.map erase)).rows.length) (hj : j.val = i.val) :
      (emit s (bs.map erase)).rows.get j = ((graph bs s).get i).map (wire bs) := by
    revert j
    rw [emit_exact]
    intro j hj
    simp only [rename,List.get_eq_getElem,List.getElem_map,hj]
  rw [he _ rfl, List.mem_map, Rel]
  exact ⟨fun ⟨x,hx,h⟩ => (wire_inj bs h) ▸ hx, fun h => ⟨u,h,rfl⟩⟩

#print axioms Study003.Emit.emit_exact
#print axioms Study003.Emit.emit_adjacent

end Study003.Emit
