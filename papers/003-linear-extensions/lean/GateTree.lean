import GateClock

/-! Compile a formula at an arbitrary offset above its arguments.
A projection emits no gate. A conjunction evaluates its left child first
and shifts the address of that result past the right child. -/
namespace Study003.Stacks.Layout.Gate
open Witness Gates Compiler
variable {I : Type} {n : ℕ}

structure Fragment where
  width : ℕ
  root : ℕ → ℕ
  items : ℕ → List Code

namespace Fragment
def var (i : ℕ) : Fragment := ⟨0,fun d => i+d,fun _ => []⟩
def bit (a : Bool) : Fragment := ⟨1,fun _ => 0,fun _ => [(0,a,0,0)]⟩
def inv (p : Fragment) : Fragment := ⟨p.width+1,fun _ => 0,fun d =>
  p.items d ++ [(1,false,p.root d,0)]⟩
def both (p q : Fragment) : Fragment := ⟨p.width+q.width+1,fun _ => 0,fun d =>
  p.items d ++ (q.items (d+p.width) ++ [(2,false,p.root d+q.width,q.root (d+p.width))])⟩
end Fragment

def fragment (r : I → ℕ) : Witness.Tree I → Fragment
  | .var i => .var (r i)
  | .const a => .bit a
  | .inv p => .inv (fragment r p)
  | .both p q => .both (fragment r p) (fragment r q)

theorem ops_length (p : Circuit n m) : (ops p).length + n = m := by
  induction p with
  | done => exact zero_add _
  | step g p ih => simp only [ops,List.length_cons]; omega

theorem frag_width (r : I → ℕ) (u : Witness.Tree I) : (fragment r u).width = u.size := by
  induction u <;> simp_all [fragment,Witness.Tree.size,Fragment.var,Fragment.bit,
    Fragment.inv,Fragment.both]

theorem prev (u : Witness.Tree I) (r : I → Fin n) (i : Fin n) :
    ((u.build r).prev i).val = i.val+u.size := by
  induction u generalizing n with
  | var | const => rfl
  | inv u h => simp [Witness.Tree.build,Witness.Tree.size,h,Nat.add_assoc]
  | both u v h g => simp [Witness.Tree.build,Witness.Tree.size,h,g,Nat.add_assoc]

theorem frag_eq (u : Witness.Tree I) (r : I → ℕ) (d : ℕ) (w : I → Fin n)
    (e : ∀ i, (w i).val = r i+d) :
    ops (u.build w).p = (fragment r u).items d ∧
    (u.build w).root.val = (fragment r u).root d := by
  induction u generalizing n d with
  | var i => exact ⟨rfl,e i⟩
  | const a => exact ⟨rfl,rfl⟩
  | inv u h =>
    obtain ⟨a,b⟩ := h d w e
    simp [Witness.Tree.build,fragment,Fragment.inv,ops_join,a,b,ops,code]
  | both u v h g =>
    obtain ⟨a,b⟩ := h d w e
    obtain ⟨c,f⟩ := g (d+u.size) ((u.build w).prev ∘ w) (fun i => by
      simp only [Function.comp_apply,prev,e,Nat.add_assoc])
    simp [Witness.Tree.build,fragment,Fragment.both,ops_join,a,b,c,f,ops,code,prev,frag_width]

theorem frag_len (u : Witness.Tree I) (w : I → Fin n) (d : ℕ) :
    ((fragment (fun i => (w i).val) u).items d).length =
      (fragment (fun i => (w i).val) u).width := by
  induction u generalizing d <;>
    simp_all [fragment,Fragment.var,Fragment.bit,Fragment.inv,Fragment.both,Nat.add_assoc]

#print axioms frag_eq

end Study003.Stacks.Layout.Gate
