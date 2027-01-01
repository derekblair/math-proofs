import URMPostorderGraphVolume

/-!
Packet through grouping. Only the packet bits and suffix are inputs.
The last state contains the exact packet stacks for Release.start
and a tape recording the assignment of each occurrence. Slot numbering
is used only in the interpretation of that output.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Allocate
open URMSeparator
open Trial (Word)
variable {p w : Nat}

inductive State where
  | find (s : Planner.State)
  | group (s : Groups.State)

def start (i : Word) := State.find (Planner.start i)

def step : State → Option State
  | .find s => match Planner.step s with
    | some t => some (.find t)
    | none => match s with
      | .search a (.done c x o) => some (.group (.restore (Restore.start a c x o)))
      | _ => none
  | .group s => (Groups.step s).map .group

def Fits (B : Nat) : State → Prop
  | .find s => ∃ b, b+1 ≤ B ∧ Planner.Fits b s
  | .group s => Groups.cells s+1 ≤ B

def extra (j d m p : Nat) := Groups.time j d m p (Volume.cap p d j)
def time (N p m d j : Nat) := Planner.time N p m d j + (extra j d m p+1)
def space (N s p m d j : Nat) := 4*Planner.space N s p m d j+extra j d m p+12

private theorem find {s t : Planner.State} {b B n : Nat} (r : Run Planner.step s n t)
    (cap : ∀ i z, Run Planner.step s i z → i ≤ n ∧ Planner.Fits b z) (le : b+1 ≤ B) :
    Segment step (Fits B) (.find s) n (.find t) := by
  induction r with
  | nil => exact .nil _
  | next e _ ih =>
    refine .next ⟨b,le,(cap 0 _ (.nil _)).2⟩ (by simp only [step,e]) (ih ?_)
    intro i z q
    obtain ⟨l,h⟩ := cap _ z (.next e q)
    exact ⟨Nat.le_of_succ_le_succ l,h⟩

private theorem group {s t : Groups.State} {B n : Nat} (r : Run Groups.step s n t)
    (le : Groups.cells s+n+1 ≤ B) :
    Segment step (Fits B) (.group s) n (.group t) := by
  induction r with
  | nil => exact .nil _
  | next e _ ih =>
    have := Groups.growth _ _ e
    exact .next (by rw [Fits]; omega) (by simp only [step,e,Option.map_some]) (ih (by omega))

private theorem entry {es : List (Row p w)} {tail : Word} {j b : Nat} {o : Frame.Stack}
    (a : Planner.Fits b (Planner.finish es tail j o)) :
    Groups.cells (Groups.start es tail j o) ≤ 4*b+11 := by
  obtain ⟨n,l,h⟩ := a
  simp only [Guess.Fits,Agenda.Context.size,Frame.Item.size] at h
  simp only [Groups.start,Groups.cells,Restore.start,Restore.size,Frame.Item.size]
  omega

theorem pass (es : List (Row p w)) (tail : Word) :
    let N := (packet es).length
    let u := Build.labels names es
    let j := (Build.search (Build.graph names es) u).2.1
    let s := start (packet es++tail)
    let t := State.group (Groups.finish es tail)
    ∃ n, n ≤ time N p es.length u.length j ∧ Run step s n t ∧ step t = none ∧
      Owners.read es (Owners.output es) = ([],[(Build.group names es).2.2]) ∧
      Owners.planOf (Release.start es tail) (Owners.output es) = plan (packet es++tail) ∧
      ∀ i z, Run step s i z → i ≤ n ∧ Fits (space N tail.length p es.length u.length j) z := by
  intro N u j s t
  let b := Planner.space N tail.length p es.length u.length j
  let B := space N tail.length p es.length u.length j
  obtain ⟨n,o,l,r,h,_,_,_,cap⟩ := Planner.pass es tail
  have first := find (B := B) r cap (by change b+1 ≤ 4*b+_+12; omega)
  have atEnd := (cap n _ r).2
  have bound := entry atEnd
  obtain ⟨m,c,q⟩ := Groups.pass es tail j (Volume.cap p u.length j) h (Volume.boundFile es h)
  have len : (Labels.labels es).length = u.length := by
    unfold u; rw [← Labels.eq_labels,List.length_map]
  rw [len] at c
  change m ≤ extra j u.length es.length p at c
  change Groups.cells (Groups.start es tail j o) ≤ 4*b+11 at bound
  have room : Groups.cells (Groups.start es tail j o)+m+1 ≤ B := by
    change _ ≤ 4*b+extra j u.length es.length p+12
    omega
  have last := group q room
  have full : Segment step (Fits B) s (n+(m+1)) t :=
    first.append (.next ⟨b,by change b+1 ≤ 4*b+_+12; omega,atEnd⟩ rfl last)
  have endFit : Fits B t := Nat.le_trans (Nat.add_le_add_right (q.growth _ Groups.growth) 1) room
  refine ⟨_,Nat.add_le_add l (Nat.succ_le_succ c),full.run,rfl,
    Owners.agree es h,Owners.numbered es tail h,?_⟩
  intro i z trace
  have early := (full.run.split rfl trace).1
  exact ⟨early,full.prefixBound endFit trace early⟩

end URMBitRun.Graph.Allocate

#print axioms URMBitRun.Graph.Allocate.step
#print axioms URMBitRun.Graph.Allocate.Fits
#print axioms URMBitRun.Graph.Allocate.pass
