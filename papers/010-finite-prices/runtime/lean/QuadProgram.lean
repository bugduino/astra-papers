import SplitWalk
namespace PriceTime.Quad
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {Γ : Ctx Input}

lemma up (h : Fast Γ (fun z => Radix.key _ (chunk z))) :
    Fast Γ (fun z => Radix.key _ (lower z).1) ∧ Fast Γ (fun z => Radix.key _ (top z)) := by
  have t := Fast.parts (v:=chunk) h (.num _)
  have f : Fast Γ (fun z => Radix.key _ (lower z)) :=
    t.1.congr fun z => halfKey (chunk z).1
  have r := Fast.parts (v:=lower) f (.num _)
  exact ⟨r.1,combine (a:=fun z => (lower z).2) (b:=fun z => (chunk z).2)
    r.2 t.2 (.num _)⟩
lemma front : Fast plan.outer (fun z => Radix.key _ (chunk z)) :=
  Fast.arg 1 (fun _ => rfl) sourceWidth

lemma startBoth : Fast plan.outer (plan.src plan.a) ∧ Fast plan.outer (plan.src plan.c) := by
  have k := up front
  have p := Fast.parts (v:=fun z => (lower z).1) k.1 sizeHalf
  have x := fixedMap (fun x => (ports x).1.1) (a:=top) k.2
  have y := fixedMap (fun x => (ports x).2.1) (a:=top) k.2
  exact ⟨combine (a:=fun z => (lower z).1.1) (b:=fun z => (ports (top z)).1.1) p.1 x (.num _),
    combine (a:=fun z => (lower z).1.2) (b:=fun z => (ports (top z)).2.1) p.2 y (.num _)⟩

lemma advanceChild (f : ∀ i, Task (i+1) → Task i) (port : Head → Keys) :
    Fast (plan.second f) (fun z => Radix.key _
      ((Walk.fast z.1 (f z.1 z.2)).1,port (top z))) := by
  have k : Fast (plan.second f) (fun z => Radix.key _ (chunk z)) :=
    Fast.arg 2 (fun _ => rfl) sourceWidth
  have t := fixedMap port (a:=top) (up k).2
  let y (z : Input) := Walk.fast z.1 (f z.1 z.2)
  have prev : Fast (plan.second f) (fun z => Radix.key _ (y z)) :=
    Fast.arg 0 (fun _ => rfl) (childWidth f)
  have r := Fast.parts (v:=y) prev (.num _)
  exact combine (a:=fun z => (y z).1) (b:=fun z => port (top z)) r.1 t (.num _)

lemma combineTime (s : Fast Γ (fun z => Radix.size (Vertex z.1)))
    (orig : Fast Γ (fun z => Radix.key _ (chunk z)))
    (ka : Fast Γ (fun z => Radix.key _ (A z))) (kb : Fast Γ (fun z => Radix.key _ (B z)))
    (kc : Fast Γ (fun z => Radix.key _ (C z))) (kd : Fast Γ (fun z => Radix.key _ (D z))) :
    Fast Γ plan.output := by
  have aa := Fast.parts (v:=A) ka (.num _)
  have bb := Fast.parts (v:=B) kb (.num _)
  have cc := Fast.parts (v:=C) kc (.num _)
  have dd := Fast.parts (v:=D) kd (.num _)
  let t (z : Input) := ((A z).2,(B z).2)
  let v (z : Input) := ((C z).2,(D z).2)
  have r := combine (a:=fun z => (A z).2) (b:=fun z => (B z).2) aa.2 bb.2 (.num _)
  have l := combine (a:=fun z => (C z).2) (b:=fun z => (D z).2) cc.2 dd.2 (.num _)
  have pair := combine (a:=t) (b:=v) r l (.num _)
  have arg := combine (a:=top) (b:=fun z => (t z,v z)) (up orig).2 pair (.num _)
  let h (z : Input) := finish (top z,t z,v z)
  have hv := fixedMap finish (a:=fun z => (top z,t z,v z)) arg
  have hot := Fast.parts (v:=h) hv (.num _)
  let p (z : Input) := ((B z).1,(D z).1)
  have y := combine (a:=fun z => (B z).1) (b:=fun z => (D z).1) bb.1 dd.1 s
  let z' (z : Input) := (Walk.halve z.1).symm (p z,(h z).1)
  have head : Fast Γ (fun z => Radix.key _ (z' z)) :=
    (combine (a:=p) (b:=fun z => (h z).1) y hot.1 (.num _)).congr fun z =>
      (unhalfKey (n:=z.1) (p z,(h z).1)).symm
  apply (combine (a:=z') (b:=fun z => (h z).2) head hot.2 (.num _)).congr
  intro z
  exact congrArg (Radix.key _) (rotated z.1 z.2).symm

lemma finishTime : Fast plan.join plan.output := by
  have n : Fast plan.join level := Fast.arg 4 (fun _ => rfl) plan.indexSmall.widths
  have g : Fast plan.join (fun z => Walk.bits (level z)) := by
    have r := (Fast.num 2).power n (show Small plan.join level from plan.indexSmall)
    exact ((Fast.num 184).mul (r.sub (.num 1))).congr fun z => (bitsValue _).symm
  exact combineTime (cubeLen g smallDim) (Fast.arg 5 (fun _ => rfl) sourceWidth)
    (Fast.arg 3 (fun _ => rfl) (childWidth plan.a)) (Fast.arg 2 (fun _ => rfl) (childWidth plan.b))
    (Fast.arg 1 (fun _ => rfl) (childWidth plan.c)) (Fast.arg 0 (fun _ => rfl) (childWidth plan.d))

theorem checked : plan.Checks :=
  ⟨sourceWidth,startBoth.1,advanceChild a (fun x => (ports x).1.2),startBoth.2,
    advanceChild c (fun x => (ports x).2.2),finishTime⟩
#print axioms checked
end
end PriceTime.Quad
