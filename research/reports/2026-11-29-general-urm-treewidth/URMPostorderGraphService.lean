import URMPostorderGraphHandoff

/-!
Expose just the script, slot count and local table storage to the
trial handler. The suffix stays parked even during a call. No
planner state, packet counters or columns are service arguments.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Handoff
open Trial Script Setup Clocks Width
variable {σ β : Type} {p w t U L P T k n : Nat}

structure Desk (β : Type) where
  script : Lookup.Tape
  slots : Nat
  data : Option β

def empty (d : Code p w t) : Desk β := ⟨Tape.file d,t+1,none⟩

def cells (v : β → Nat) (d : Desk β) :=
  2*d.script.length+d.slots+match d.data with | none => 0 | some x => v x

def project (x : Index.Aux (Payload σ β)) : Option β :=
  match x.user with
  | .tables y => some y
  | _ => none

def expose (x : ClientOf σ β) : Desk β :=
  let c := x.2.2
  ⟨c.script,c.slots,project c.payload⟩

def pack (saved : Word) (d : Desk β) : ClientOf σ β :=
  let x : Payload σ β := match d.data with
    | none => .idle
    | some t => .tables t
  (.done,{},⟨.form .done,saved,[],d.script,[],d.slots,0,0,0,Index.init x⟩)

theorem unpack (saved : Word) (d : Desk β) : expose (σ := σ) (pack saved d) = d := by
  obtain ⟨s,b,y⟩ := d
  cases y <;> rfl

def handler (f : Handler (Desk β)) : Handler (ClientOf σ β) := fun z =>
  let u := f (z.1,expose z.2)
  (u.1,u.2.1,pack z.2.2.2.saved u.2.2)

def effect (act : Word → Desk β → Desk β) (u : Word) (x : ClientOf σ β) :=
  pack (σ := σ) x.2.2.saved (act u (expose x))

def Good (saved : Word) (good : Desk β → Prop) (x : ClientOf σ β) :=
  ∃ d, good d ∧ x = pack saved d

def allowance (saved : Word) (P : Nat) := P+saved.length+25

variable (a : Writer σ) (v : β → Nat) (saved : Word)

theorem room (d : Desk β) :
    Index.used (cost a v) (pack saved d) = allowance saved (cells v d) := by
  obtain ⟨s,b,y⟩ := d
  cases y <;>
    simp only [Index.used,Setup.size,bits,pack,Columns.bits,Index.init,Index.cost,Dict.credit,
      Probe.start,Probe.cells,List.length_nil,cost,cells,allowance] <;> omega

variable {f : Handler (Desk β)} {good : Desk β → Prop} {act : Word → Desk β → Desk β}

private theorem liftCall {x y : Word × Desk β}
    (h : Call f (cells v) (k+P) x n y) :
    Call (handler f) (Index.used (cost a v)) (k+allowance saved P)
      (x.1,pack saved x.2) n (y.1,pack saved y.2) := by
  induction h with
  | ret ok e =>
    refine .ret ?_ ?_
    · rw [room]; unfold allowance; omega
    · simp only [handler,unpack,e]; rfl
  | more ok e _ ih =>
    refine .more ?_ ?_ ih
    · rw [room]; unfold allowance; omega
    · simp only [handler,unpack,e]; rfl

theorem service (h : Service f (cells v) k P T good act) :
    Service (handler f) (Index.used (cost a v)) k (allowance saved P) T
      (Good saved good) (effect act) := by
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    rw [room]
    have := h.fits d hd
    unfold allowance; omega
  · rintro u len _ ⟨d,hd,rfl⟩
    obtain ⟨g,m,l,b⟩ := h.call u len d hd
    rw [effect,unpack]
    exact ⟨⟨_,g,rfl⟩,m,l,liftCall a v saved b⟩

private theorem folds (act : Word → Desk β → Desk β) (us : List Word) (d : Desk β) :
    us.foldr (effect (σ := σ) act) (pack saved d) = pack saved (us.foldr act d) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldr_cons,List.foldr_cons,ih,effect,unpack]
    rfl

def tables (read : β → List Table × Table) (x : Index.Aux (Payload σ β)) :=
  (project x).elim ([],[]) read

def decode (w t : Nat) (read : β → List Table × Table) (d : Desk β) : Env t × Table :=
  let z := d.data.elim ([],[]) read
  ((Tape.view w t d.script,z.1),z.2)

theorem observe (w t : Nat) (read : β → List Table × Table) (x : ClientOf σ β) :
    Clocks.read w t (tables read) x = decode w t read (expose x) := rfl

def run (a : Writer σ) (f : Handler (Desk β)) :=
  Setup.run (Index.boot .idle) (Clocks.step (Index.route (search a))) (handler f)

/-- A masked writer and a service on the smaller desk suffice. The
event equation is needed only at actual offers. The final observation
is still the keyed root table for the specified branch and competition. -/
theorem execute (es : List (Row p w)) (tail : Word) (best : Keyed.Best)
    (branch : Keyed.Branch (width es) (key (width es+1)))
    (read : β → List Table × Table)
    (write : Produces a es tail U L)
    (h : Service f (cells v) (total (width es+1)) P T good act)
    (hx : good (empty (tree es)))
    (event : let b := width es+1
             let view := decode w (width es) read
             ∀ pre u post, rounds (total b) (tree es).nodes = pre ++ u::post →
              u.length = total b → ∀ y, good y → y = post.foldr act (empty (tree es)) →
              view (act u y) =
                (jobs (Keyed.rules best branch)).event (key b) (proposal b) (value u) (view y)) :
    let N := (packet es).length
    let b := width es+1
    let k := total b
    let D := (tree es).nodes
    let E := envelope N + tail.length
    let M := max (space es tail L) (E+12)
    ∃ n y, n ≤ 7*N + Index.work N + Resume.time es + U + E + 7 + D*cycle k + (D*2^k)*T ∧
      Run (run a f) (input es tail) n (.solve (Trial.start 0 k,y)) ∧
      decode w (width es) read (expose y) =
        (([],[table (Keyed.rules best branch) (proposal b) (tree es)]),[]) ∧
      ∀ i s, Run (run a f) (input es tail) i s →
        i ≤ n ∧ Process.space (Index.used (cost a v)) s ≤
          max M (D+k+2+allowance tail.reverse P) + 2 := by
  intro N b k D E M
  obtain ⟨j,le,plan⟩ := planning a v es tail write
  have h0 : Good tail.reverse good (client (α := Index.Aux (Payload σ β)) tail
      (tree es) (Index.init .idle)) := ⟨_,hx,rfl⟩
  have eq : client tail (tree es) (Index.init (.idle : Payload σ β)) =
      pack tail.reverse (empty (tree es)) := rfl
  have ev : ∀ pre u post, rounds k D = pre ++ u::post → u.length = k →
      ∀ y : ClientOf σ β, Good tail.reverse good y →
      y = post.foldr (effect act) (client tail (tree es) (Index.init .idle)) →
      Clocks.read w (width es) (tables read) (effect act u y) =
        (jobs (Keyed.rules best branch)).event (key b) (proposal b) (value u)
          (Clocks.read w (width es) (tables read) y) := by
    rintro pre u post part len _ ⟨d,g,rfl⟩ same
    rw [eq,folds] at same
    have same' := congrArg expose same
    rw [unpack,unpack] at same'
    rw [observe,observe,effect,unpack,unpack]
    exact event pre u post part len d g same'
  obtain ⟨m,y,small,r,z,bound⟩ := Index.execute es tail best branch (tables read)
    (search := search a) (u := cost a v) plan (service a v tail.reverse h) h0 rfl ev
  refine ⟨m,y,?_,r,z,fun i s q => ?_⟩
  · unfold E D k b N
    omega
  obtain ⟨early,room'⟩ := bound i s q
  refine ⟨early,Nat.le_trans room' ?_⟩
  have fixed : Index.cost (cost a v) (Index.init .idle) = 12 := rfl
  rw [fixed]
  change max (max (Index.limit N tail.length 2) (max (space es tail L) (E+12)))
    (D+k+2+allowance tail.reverse P)+2 ≤ _
  unfold M space N
  omega

end URMBitRun.Graph.Handoff

#print axioms URMBitRun.Graph.Handoff.unpack
#print axioms URMBitRun.Graph.Handoff.handler
#print axioms URMBitRun.Graph.Handoff.room
#print axioms URMBitRun.Graph.Handoff.service
#print axioms URMBitRun.Graph.Handoff.observe
#print axioms URMBitRun.Graph.Handoff.execute
