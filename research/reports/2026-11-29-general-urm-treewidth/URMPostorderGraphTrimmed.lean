import URMPostorderGraphAddresses
import URMPostorderGraphResume

/-!
From packet bits through an explicit file of forks and occurrence
addresses. Only the Release stacks and that file remain at halt.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Trim
open URMSeparator
open Trial (Word)
variable {p w : Nat}

def time (m d : Nat) := (2*d+1)*(3*m+5)+m*(m+1)+1

theorem total (es : List (Row p w)) : toll (ordered es) = es.length*(es.length+1) := by
  have h := (addresses es).2
  rw [toll,h.sum_nat,h.length_eq]
  generalize es.length = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.sum_append_nat,List.length_append,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,Nat.succ_mul m (m+1+1),Nat.mul_succ m (m+1)]
    omega

def duration (es : List (Row p w)) :=
  Claim.count (Owners.bags es)*(3*es.length+4)+forks (Owners.bags es)+es.length*(es.length+1)+1

theorem pass (es : List (Row p w)) {o : Frame.Stack}
    (h : Traversal.Written p (Owners.bags es) [] o) :
    Run step (start (Owners.output es)) (duration es) (finish (output es)) := by
  obtain ⟨n,l,r⟩ := visit es h (fun _ => true) [] [] []
  simp only [List.append_nil] at r
  rw [duration,← total]
  subst n
  exact r.append (.one rfl)

def budget (es : List (Row p w)) := time es.length (Build.labels names es).length

def space (es : List (Row p w)) :=
  (2*(Build.labels names es).length+1)*(es.length+1)+3+budget es

theorem length (es : List (Row p w)) (d : Bags) (h : Claim.Pred p w) :
    (Claim.file es d h).length = Claim.count d*(es.length+1) := by
  induction d generalizing h with
  | empty => simp [Claim.file,Claim.count]
  | bag s j l r il ir =>
    simp only [Claim.file,Claim.block,Claim.line,List.length_append,List.length_cons,
      List.length_map,il,ir,Claim.count,Nat.add_mul,Nat.one_mul]

theorem bounded (es : List (Row p w)) :
    ∃ n, n ≤ budget es ∧ Span step cells (space es)
      (start (Owners.output es)) n (finish (output es)) := by
  obtain ⟨_,_,_,_,h,_⟩ := Planner.pass es []
  have r := pass es h
  have le : Claim.count (Owners.bags es) ≤ 2*(Build.labels names es).length+1 :=
    Volume.visits _ _ (Shape.distinct_nodup _) _ _
  have z := Nat.mul_le_mul_right (es.length+1) le
  have l : duration es ≤ budget es := by
    have := forks_le (Owners.bags es)
    have u := Nat.mul_le_mul_right (3*es.length+4) le
    unfold duration budget time
    rw [show 3*es.length+5 = (3*es.length+4)+1 from rfl,
      Nat.mul_succ (2*(Build.labels names es).length+1) (3*es.length+4)]
    omega
  refine ⟨_,l,r.span growth ?_⟩
  simp only [cells,start,size,Owners.output,List.length_reverse,length,List.length_nil,space]
  omega

end URMBitRun.Graph.Trim

namespace URMBitRun.Graph.Trimmed
open URMSeparator
open Trial (Word)
variable {p w : Nat}

inductive State where
  | group (s : Allocate.State)
  | trim (r : Release.State) (s : Trim.State)

def step : State → Option State
  | .group s => match Allocate.step s with
    | some t => some (.group t)
    | none => match s with
      | .group (.done r o) => some (.trim r (Trim.start o))
      | _ => none
  | .trim r s => (Trim.step s).map (.trim r)

noncomputable def cells : State → Nat
  | .group s => Resume.reserve s+1
  | .trim r s => Release.cells r+Trim.cells s+1

def time (es : List (Row p w)) := Resume.time es + (Trim.budget es+1)
def space (es : List (Row p w)) (tail : Word) :=
  max (Resume.space es tail) (Release.cells (Release.start es tail)+Trim.space es)+1

def start (i : Word) := State.group (Allocate.start i)
def finish (es : List (Row p w)) (tail : Word) :=
  State.trim (Release.start es tail) (Trim.finish (Trim.output es))

theorem pass (es : List (Row p w)) (tail : Word) :
    let s := start (packet es++tail)
    let t := finish es tail
    ∃ n, n ≤ time es ∧ Run step s n t ∧ step t = none ∧
      (Trim.ordered es).Trim ∧ (Trim.ordered es).rows.Perm (List.range es.length) ∧
      Trim.fetch es (Trim.ordered es) = (Build.group names es).2.2 ∧
      ∀ i z, Run step s i z → i ≤ n ∧ cells z ≤ space es tail := by
  intro s t
  obtain ⟨n,h,r,_,_,_,cap⟩ := Allocate.pass es tail
  obtain ⟨m,k,q⟩ := Trim.bounded es
  let B := space es tail
  have pre : Span Allocate.step Resume.reserve (Resume.space es tail)
      (Allocate.start (packet es++tail)) n (.group (Groups.finish es tail)) := by
    exact Resume.span r (fun _ _ a => (cap _ _ a).2)
  have first := pre.lift (g := step) (space := cells) (limit := B) State.group
    (by intro x hx; rw [cells]; unfold B space; omega)
    (by intro x y e; simp only [step,e])
  have last := q.lift (g := step) (space := cells) (limit := B)
    (State.trim (Release.start es tail))
    (by intro x hx; rw [cells]; unfold B space; omega)
    (by intro x y e; simp only [step,e,Option.map_some])
  have full := first.append (.next (first.bound first.run (Nat.le_refl _)) rfl last)
  refine ⟨_,Nat.add_le_add h (Nat.succ_le_succ k),full.run,rfl,
    (Trim.addresses es).1,(Trim.addresses es).2,Trim.exactTree es,?_⟩
  intro i z a
  have le := (full.run.split rfl a).1
  exact ⟨le,full.bound a le⟩

end URMBitRun.Graph.Trimmed

#print axioms URMBitRun.Graph.Trim.total
#print axioms URMBitRun.Graph.Trim.pass
#print axioms URMBitRun.Graph.Trim.length
#print axioms URMBitRun.Graph.Trim.bounded
#print axioms URMBitRun.Graph.Trimmed.step
#print axioms URMBitRun.Graph.Trimmed.pass
