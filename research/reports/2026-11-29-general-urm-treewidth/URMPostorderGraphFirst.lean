import URMPostorderGraphPairing
import URMPostorderGraphIndex

/-!
From packet bits to the first local call of the first width guess.
Park the suffix, width, stride, masks and score column. No list of
vertices, name count, graph predicate or externally loaded guess.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.First
open Trial (Word)
open URMSeparator
variable {p w : Nat}

abbrev Front := Process.Phase (Setup.Client (Clocks.Data (Index.Aux Unit)))

def advance : Front → Option Front :=
  Setup.run (Clocks.blank (Index.init ())) (Clocks.step (Index.route some)) (fun x => (true,x))

def usage := Process.space (Setup.size (Clocks.bits (Index.cost (fun _ : Unit => 0))))

def ready : Front → Bool
  | .setup s => decide (s.2.2.1 = .done ∧ s.2.2.2.2.pc = .plan ∧ (Index.load s).pc = .done)
  | _ => false

private theorem fixed (s : Front) (h : ready s = true) : advance s = some s := by
  cases s with
  | setup s =>
    obtain ⟨a,b,c⟩ := of_decide_eq_true h
    simp only [advance,Setup.run,Process.step,Setup.prep,ite_eq_left a,Clocks.step,b,
      Index.route,ite_eq_left c]
  | _ => contradiction

structure Park where
  tail : Word
  width : Nat
  stride : Nat
  required : Word
  allowed : Word
  score : Word
  deriving DecidableEq

def Park.cells (a : Park) :=
  a.tail.length+a.width+a.stride+a.required.length+a.allowed.length+a.score.length

def parked (es : List (Row p w)) (tail : Word) : Park :=
  ⟨tail,w,Packet.stride p w,(columns es).required,(columns es).allowed,(columns es).score⟩

inductive State where
  | front (s : Front)
  | pair (a : Park) (x : Preparation.File) (s : Pairing.State)
  | call (a : Park) (s : Separate.State)

def start (bits : Word) := State.front (.input (Packet.start bits))

def load (t : Front) : Option State :=
  match t with
  | .setup s =>
    let c := s.2.2.2.1
    let d := s.2.2.2.2.payload.dict.2
    some (.pair ⟨s.1.input,s.1.w,s.1.clock,c.required,c.allowed,c.score⟩
      ⟨s.1.p,s.1.todo,[],d.todo,d.input⟩ (.collect c.x c.y []))
  | _ => none

def step : State → Option State
  | .front s => if ready s then load s else (advance s).map .front
  | .pair a x s => match Pairing.step s with
    | some y => some (.pair a x y)
    | none => match s with
      | .done i => some (.call a (Separate.start 1 {x with input := i}))
      | _ => none
  | .call a s => (Separate.step s).map (.call a)

def Fits (b : Nat) : State → Prop
  | .front s => usage s+2 ≤ b
  | .pair a x s => a.cells+x.cells+Pairing.cells s+2 ≤ b
  | .call a s => ∃ n, a.cells+n+2 ≤ b ∧ Separate.Fits n s

private theorem toReady {s t : Front} {b n : Nat}
    (r : Span advance usage b s n t) :
    ∃ i ≤ n, Segment step (Fits (b+2)) (.front s) i (.front t) := by
  induction r with
  | stop => exact ⟨0,Nat.zero_le _,.nil _⟩
  | @next x y z n h e r ih =>
    cases a : ready x with
    | false =>
      obtain ⟨i,l,t⟩ := ih
      exact ⟨i+1,by omega,.next (by rw [Fits]; omega) (by simp only [step,a,Bool.false_eq_true,
        ite_false,e,Option.map_some]) t⟩
    | true =>
      have eq : x = y := Option.some.inj ((fixed x a).symm.trans e)
      subst y
      suffices ∀ {m u}, Run advance x m u → x = u from
        ⟨0,Nat.zero_le _,by rw [this r.run]; exact .nil _⟩
      intro m u run
      induction m generalizing u with
      | zero => cases run; rfl
      | succ m ih =>
        cases run with
        | next f tail =>
          cases Option.some.inj ((fixed x a).symm.trans f)
          exact ih tail

def base (N s : Nat) := Index.limit N s 0+2

def space (N s p m d : Nat) :=
  base N s + 2*(m*p)+Separate.space p m d 1+6

def time (N p m d c : Nat) :=
  7*N+3+Index.work N+2*(m*p)+4+Separate.time p m d 1 c

private theorem parkedSize (es : List (Row p w)) (tail : Word) :
    let a := parked es tail
    let x := Preparation.file es (Labels.labels es)
    a.cells+({x with input := []} : Preparation.File).cells ≤
      usage (.setup (Index.indexed es tail ())) := by
  simp only [usage,Index.indexed,Index.embed,Index.save,Labels.finish,Labels.start,Setup.ready,
    Reader.finish,Setup.lift,Process.space,Process.used,Trial.live,Trial.cells,Trial.start,
    Trial.ones,Setup.size,Clocks.bits,Clocks.blank,Index.init,Index.cost,Dict.idle,Dict.credit,
    Probe.start,Probe.cells,Columns.bits,Packet.cells,Preparation.file,Preparation.File.cells,
    parked,Park.cells,List.length_nil,List.length_replicate]
  omega

private theorem indexed (es : List (Row p w)) (tail : Word) :
    ready (.setup (Index.indexed es tail ())) = true := by
  apply decide_eq_true
  exact ⟨rfl,rfl,rfl⟩

theorem front (es : List (Row p w)) (tail : Word) :
    let N := (packet es).length
    let U := Labels.labels es
    let b := space N tail.length p es.length U.length
    let a := parked es tail
    ∃ n ≤ 7*N+3+Index.work N+2*(es.length*p)+4,
      Segment step (Fits b) (start (packet es ++ tail)) n
        (.call a (Separate.start 1 (Preparation.file es U))) ∧
      a.cells+Separate.space p es.length U.length 1+2 ≤ b := by
  let U := Labels.labels es
  let x := Preparation.file es U
  let y := {x with input := []}
  let N := (packet es).length
  let B := base N tail.length
  let b := space N tail.length p es.length U.length
  let a := parked es tail
  let s := Process.Phase.setup (Index.indexed es tail ())
  obtain ⟨n,l,r⟩ := Index.front some (fun _ : Unit => 0) () es tail (fun x => (true,x))
  have u : Span advance usage B (Setup.input es tail) n s := r
  have us : usage s ≤ B := u.bound u.run (Nat.le_refl _)
  have pa : a.cells+y.cells ≤ B := Nat.le_trans (parkedSize es tail) us
  have le : B+2 ≤ b := by unfold b space B; omega
  obtain ⟨i,hi,h⟩ := toReady u
  have widen : ∀ t, Fits (B+2) t → Fits b t := by
    intro t f
    cases t <;> simp only [Fits] at *
    · omega
    · omega
    · obtain ⟨m,l,k⟩ := f; exact ⟨m,by omega,k⟩
  have v := h.embed (g := step) (Q := Fits b) id widen (fun _ _ e => e)
  have z := Segment.stage (g := step) (Q := Fits b) (Pairing.pass es) (State.pair a y)
    (by intro t e; rw [Fits]; unfold b space; unfold B at pa; omega)
    (by intro x y e; simp only [step,e])
    (z := .call a (Separate.start 1 x)) rfl
  refine ⟨_,?_,v.append (.next (by change usage s+2 ≤ b; omega) ?_ z),?_⟩
  · unfold N at *; omega
  · change step (.front (.setup (Index.indexed es tail ()))) = _
    rw [step,indexed,ite_eq_left rfl]
    rfl
  · change a.cells+Separate.space p es.length U.length 1+2 ≤ b
    unfold b space; unfold B at pa; omega

def response (es : List (Row p w)) :=
  let u := Build.labels names es
  TerminalSearch.run (Build.graph names es) u (u.take 4) 1

def trials (es : List (Row p w)) :=
  if (Labels.labels es).length ≤ 4 then 0 else (response es).1

def Correct (es : List (Row p w)) (o : Separate.Output) :=
  if (Labels.labels es).length ≤ 4 then o = .leaf
  else Separate.Correct (Labels.labels es) 4 o (response es).2

private theorem localCall (es : List (Row p w)) :
    let U := Labels.labels es
    let x := Preparation.file es U
    let K := Separate.space p es.length U.length 1
    ∃ n o, n ≤ Separate.time p es.length U.length 1 (trials es) ∧
      Segment Separate.step (Separate.Fits K) (Separate.start 1 x) n (.done 1 x o) ∧
      Separate.Fits K (.done 1 x o) ∧ Correct es o := by
  by_cases h : (Labels.labels es).length ≤ 4
  · obtain ⟨n,b,r,f⟩ := Separate.leaf es 1 h
    refine ⟨n,.leaf,?_,r,f,by simp [Correct,h]⟩
    unfold Separate.time Schedule.space
    omega
  · have nd : (Reply.ids (Labels.labels es)).Nodup := by
      rw [Reply.ids,Labels.eq_labels,Build.labels]
      exact Shape.distinct_nodup _
    obtain ⟨n,o,b,r,f,z⟩ := Separate.split es 1 nd (Nat.lt_of_not_ge h)
    have eq : Reply.ids ((Labels.labels es).take 4) = (Build.labels names es).take 4 := by
      rw [Reply.ids,List.map_take,Labels.eq_labels]
    change n ≤ Separate.time p es.length (Labels.labels es).length 1
      (TerminalSearch.run _ _ (Reply.ids ((Labels.labels es).take 4)) 1).1 at b
    change Separate.Correct _ 4 o
      (TerminalSearch.run _ _ (Reply.ids ((Labels.labels es).take 4)) 1).2 at z
    rw [eq,Reply.ids,Labels.eq_labels] at b z
    refine ⟨n,o,?_,r,f,?_⟩
    · rw [trials,ite_eq_right h]; exact b
    · rw [Correct,ite_eq_right h]; exact z

def finish (es : List (Row p w)) (tail : Word) (o : Separate.Output) :=
  State.call (parked es tail) (.done 1 (Preparation.file es (Labels.labels es)) o)

theorem halt (es : List (Row p w)) (tail : Word) (o : Separate.Output) :
    step (finish es tail o) = none := rfl

/-- The input bits are the only initial data. The first guess mark is
created on the transition out of the paired-column pass. -/
theorem pass (es : List (Row p w)) (tail : Word) :
    let N := (packet es).length
    let d := (Labels.labels es).length
    let b := space N tail.length p es.length d
    ∃ n o, n ≤ time N p es.length d (trials es) ∧
      Run step (start (packet es ++ tail)) n (finish es tail o) ∧ Correct es o ∧
      ∀ i t, Run step (start (packet es ++ tail)) i t → i ≤ n ∧ Fits b t := by
  let d := (Labels.labels es).length
  let b := space (packet es).length tail.length p es.length d
  obtain ⟨i,l,a,held⟩ := front es tail
  obtain ⟨m,o,mc,r,f,z⟩ := localCall es
  have j := r.embed (g := step) (Q := Fits b) (State.call (parked es tail))
    (fun _ h => ⟨_,held,h⟩) (by intro x y e; simp only [step,e,Option.map_some])
  have all := a.append j
  refine ⟨_,o,by unfold time; omega,all.run,z,?_⟩
  intro n t u
  have le := (all.run.split (halt es tail o) u).1
  exact ⟨le,all.prefixBound ⟨_,held,f⟩ u le⟩

/-! ### What the retained columns determine

The following are observers. They do not charge the physical production
of either child file. Values outside the survivor file are irrelevant.
-/
def color : List Nat → List Bool → Nat → Bool
  | y::ys, b::bs, x => if x = y then b else color ys bs x
  | _, _, _ => false

private theorem color_map (f : Nat → Bool) (V : List Nat) (x : Nat) (h : x ∈ V) :
    color V (V.map f) x = f x := by
  induction V with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,color]
    by_cases e : x = y
    · subst y; simp
    · rw [ite_eq_right e]
      exact ih ((List.mem_cons.mp h).resolve_left e)

structure Fork where
  bag : List Nat
  leftBorder : List Nat
  leftInterior : List Nat
  rightBorder : List Nat
  rightInterior : List Nat
  deriving DecidableEq

def fork (U : List Nat) (q : Nat) (D : List Nat) (f : Nat → Bool) : Fork :=
  let W := U.take q
  let R := U.drop q
  ⟨Build.top D W,Build.border D f true W,Build.slice D f true R,
    Build.border D f false W,Build.slice D f false R⟩

def observe (p : Nat) (U : List Nat) (q : Nat) : Separate.Output → Option Fork
  | .found z gone n live bits =>
    let V := Index.read p n live
    let D := Index.read p z gone ++ Recover.decode V bits
    some (fork U q D (color V (bits.map Prod.snd)))
  | _ => none

/-- Recover exactly the parent bag and both ordered border/interior
pairs of Build.grow. In particular, default side bits cannot affect a child. -/
theorem children {terminals : Nat} {U : List (BitVec p)} {o : Separate.Output} {D : List Nat} {f : Nat → Bool}
    (h : Separate.Correct U terminals o (some (D,f))) (q : Nat) :
    observe p (Reply.ids U) q o = some (fork (Reply.ids U) q D f) := by
  obtain ⟨Z,V,bits,_,_,cover,_,rfl,del,side⟩ := h
  let u := Reply.ids U
  let v := Reply.ids V
  let g := color v (v.map f)
  have same (b : Bool) (Y : List Nat) (sub : Y ⊆ u) :
      Build.slice D g b Y = Build.slice D f b Y := by
    apply List.filter_congr
    intro x hx
    by_cases hd : x ∈ D
    · simp [hd]
    have nz : x ∉ Reply.ids Z := by
      intro hz
      apply hd
      rw [← del]
      exact List.mem_append_left _ hz
    have mem : x ∈ v := by
      rw [show v = _ from cover]
      exact List.mem_filter.mpr ⟨sub hx,decide_eq_true nz⟩
    have eq : g x = f x := color_map _ _ _ mem
    rw [eq]
  rw [observe,Index.read_file,Index.read_file]
  change some (fork u q (Reply.ids Z ++ Recover.decode v bits) (color v (bits.map Prod.snd))) = _
  rw [del,side]
  change some (fork u q D g) = some (fork u q D f)
  have left := (List.take_sublist q u).subset
  have right := (List.drop_sublist q u).subset
  simp only [fork,Build.border,same true _ left,same false _ left,same true _ right,same false _ right]

end URMBitRun.Graph.First

#print axioms URMBitRun.Graph.First.step
#print axioms URMBitRun.Graph.First.Fits
#print axioms URMBitRun.Graph.First.Correct
#print axioms URMBitRun.Graph.First.halt
#print axioms URMBitRun.Graph.First.front
#print axioms URMBitRun.Graph.First.pass
#print axioms URMBitRun.Graph.First.children
