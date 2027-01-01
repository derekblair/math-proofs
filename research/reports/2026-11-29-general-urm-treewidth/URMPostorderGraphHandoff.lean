import URMPostorderGraphResume
import URMPostorderGraphRun

/-!
Run grouping inside the setup client, starting with its own incident
dictionary. The writer sees just the restored packet and the masks.
At return its entire state consists of the restored packet and a
numbered preorder, transferred in place to the serial pass. Only
trial service can use the extra table representation.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Handoff
open Trial Script Setup Clocks Width
variable {σ β : Type} {p w U L P T : Nat}

inductive Stage (σ : Type) where
  | masks (r : Release.State) (o : Mask.Tape)
  | work (s : σ)
  | done (r : Release.State) (file : Lookup.Tape)

structure Writer (σ : Type) where
  move : Stage σ → Option (Stage σ)
  cells : σ → Nat

def charge (a : Writer σ) : Stage σ → Nat
  | .masks r o => Release.cells r+2*o.length+2
  | .work s => a.cells s+2
  | .done r file => Release.cells r+2*file.length+2

def Produces (a : Writer σ) (es : List (Row p w)) (tail : Word) (U L : Nat) :=
  let r := Release.start es tail
  let last := Stage.done (σ := σ) r (Serial.preorder (tree es))
  ∃ n, n ≤ U ∧ Span a.move (charge a) L (.masks r (Owners.output es)) n last ∧
    a.move last = none

inductive Payload (σ β : Type) where
  | idle
  | group (s : Allocate.State)
  | write (s : Stage σ)
  | tables (x : β)

abbrev StoreOf (σ β : Type) := S (Index.Aux (Payload σ β))
abbrev ClientOf (σ β : Type) := Client (Data (Index.Aux (Payload σ β)))

/-- Reserve two dispatch bits. Each unit of the grouping reserve
covers three bits. Its minimum is used only in this space measure. -/
noncomputable def cost (a : Writer σ) (v : β → Nat) : Payload σ β → Nat
  | .idle => 2
  | .group s => 2+3*Resume.reserve s
  | .write s => 2+charge a s
  | .tables x => 2+v x

/-- Relabel the index's payload at the end of the dictionary pass.
Transfer the reader and dictionary stacks without copying them. -/
def borrow (s : StoreOf σ β) : First.Front :=
  let a := s.2.2.2.2.payload
  .setup (s.1,s.2.1,s.2.2.1,s.2.2.2.1,
    blank (⟨a.pc,a.rx,a.ry,a.dict,()⟩ : Index.Aux Unit))

def hold (x : Payload σ β) : StoreOf σ β :=
  (Packet.start [],Trial.start 0 0,.done,{},blank {Index.init x with pc := .done})

def search (a : Writer σ) (s : StoreOf σ β) : Option (StoreOf σ β) :=
  match s.2.2.2.2.payload.user with
  | .idle => some (hold (.group (Resume.front (borrow s))))
  | .group u => match Allocate.step u with
    | some t => some (hold (.group t))
    | none => match u with
      | .group (.done r o) => some (hold (.write (.masks r o)))
      | _ => none
  | .write u => match a.move u with
    | some t => some (hold (.write t))
    | none => match u with
      | .done r file => some (placing r file (Index.init .idle))
      | _ => none
  | .tables _ => none

def step (a : Writer σ) : StoreOf σ β → Option (StoreOf σ β) :=
  prep (Clocks.step (Index.route (search a)))

noncomputable def live (a : Writer σ) (v : β → Nat) :=
  Process.used (Index.used (cost a v))

theorem give (a : Writer σ) (r : Release.State) (file : Lookup.Tape)
    (stop : a.move (.done r file) = none) :
    step (β := β) a (hold (.write (.done r file))) =
      some (placing r file (Index.init .idle)) := by
  change (match a.move (.done r file) with
    | some t => some (hold (.write t))
    | none => some (placing r file (Index.init .idle))) = _
  rw [stop]

private theorem parked (a : Writer σ) (v : β → Nat) (x : Payload σ β) :
    live a v (hold x) = 29+cost a v x := by
  simp only [live,hold,Index.used,Process.used,Packet.cells,Packet.start,Trial.live,Trial.cells,
    Trial.start,ones,Setup.size,Columns.bits,bits,blank,Index.init,Index.cost,Dict.credit,
    Probe.start,Probe.cells,List.length_replicate,List.length_nil]
  omega

private theorem released (a : Writer σ) (v : β → Nat) (r : Release.State) (file : Lookup.Tape)
    (empty : r.saved = []) :
    live a v (placing r file (Index.init .idle)) ≤ 31+charge a (.done r file) := by
  simp only [live,placing,Index.used,Process.used,Packet.cells,Trial.live,Trial.cells,
    Trial.start,ones,Setup.size,bits,store,blank,Index.init,Index.cost,Dict.credit,
    Probe.start,Probe.cells,List.length_replicate,List.length_nil,cost,charge,Release.cells,empty]
  omega

def space (es : List (Row p w)) (tail : Word) (L : Nat) :=
  max (Index.limit (packet es).length tail.length 2) (31+max (3*Resume.space es tail) L)

/-- The setup contract required by Index.execute, now conditional
only on the writer starting at ownership masks. Three transitions
lend the stacks, start the writer and return the stacks. -/
theorem planning (a : Writer σ) (v : β → Nat) (es : List (Row p w)) (tail : Word)
    (write : Produces a es tail U L) :
    ∃ n, n ≤ Resume.time es+U+3 ∧
      Span (step a) (live a v) (space es tail L)
        (Index.indexed es tail .idle) n (serial es tail (tree es) (Index.init .idle)) := by
  let M := space es tail L
  let r := Release.start es tail
  let file := Serial.preorder (tree es)
  have low : 31+3*Resume.space es tail ≤ M :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) (Nat.le_max_right _ _)
  have high : 31+L ≤ M :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)
  obtain ⟨_,_,init⟩ := Index.populate (search a) (cost a v) .idle es tail
  have ready : live a v (Index.indexed es tail .idle) ≤ M :=
    Nat.le_trans (init.bound init.run (Nat.le_refl _)) (Nat.le_max_left _ _)
  obtain ⟨i,h,group⟩ := Resume.pass es tail
  have first := group.lift (g := step a) (space := live a v) (limit := M)
    (fun s => hold (.group s)) (by
      intro s hs
      rw [parked,cost]
      omega) (by
      intro s t e
      change (match Allocate.step s with
        | some u => some (hold (.group u))
        | none => match s with
          | .group (.done x o) => some (hold (.write (.masks x o)))
          | _ => none) = _
      rw [e])
  obtain ⟨j,k,z,stop⟩ := write
  have last := z.lift (g := step a) (space := live a v) (limit := M)
    (fun s => hold (.write s)) (by
      intro s hs
      rw [parked,cost]
      omega) (by
      intro s t e
      change (match a.move s with
        | some u => some (hold (.write u))
        | none => match s with
          | .done x f => some (placing x f (Index.init .idle))
          | _ => none) = _
      rw [e])
  have endFit : live a v (placing r file (Index.init .idle)) ≤ M :=
    Nat.le_trans (released a v r file rfl)
      (Nat.le_trans (Nat.add_le_add_left (z.bound z.run (Nat.le_refl _)) 31) high)
  have ret := last.append (.next (last.bound last.run (Nat.le_refl _))
    (give a r file stop) (.stop endFit))
  have main := first.append (.next (first.bound first.run (Nat.le_refl _)) rfl ret)
  exact ⟨_,by omega,.next ready rfl main⟩

end URMBitRun.Graph.Handoff

#print axioms URMBitRun.Graph.Handoff.search
#print axioms URMBitRun.Graph.Handoff.give
#print axioms URMBitRun.Graph.Handoff.planning
