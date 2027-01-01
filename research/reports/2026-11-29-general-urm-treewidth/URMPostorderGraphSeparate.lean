import URMPostorderGraphReset

/-!
One separator call with the same first answer as TerminalSearch.
The service owns one graph and one dictionary. It borrows the count
during setup and the clock during recovery. The final state has no
choice, excess, allowance, reached or temporary arc stacks.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Separate
open URMSeparator
open Preparation (File file)
open Links (Tape)
open Reply (ids)
variable {p w k : Nat} {U : List (BitVec p)}

inductive Output where
  | leaf
  | failed
  | found (z : Nat) (gone : Tape) (n : Nat) (live bits : Tape)
  deriving DecidableEq

def Output.cells : Output → Nat
  | .found z gone n live bits => z+n+2*(gone.length+live.length+bits.length)+2
  | .leaf => 2
  | .failed => 2

inductive State where
  | setup (x : File) (a : Allowances.State)
  | search (k : Nat) (t : Schedule.Stage)
  | read (k : Nat) (x : File) (v : Client.TrialState) (z : Nat) (gone : Tape)
      (n : Nat) (s : Recover.State)
  | reset (k : Nat) (x : File) (o : Output) (s : Reset.State)
  | done (k : Nat) (x : File) (o : Output)

def start (k : Nat) (x : File) :=
  State.setup {x with count := 0} (Allowances.start k x.count)

def step : State → Option State
  | .setup x a => match Allowances.step a with
    | some b => some (.setup x b)
    | none => match a.pc with
      | .done leaf =>
        let y := {x with count := a.vertices}
        let v := Allowances.controller a
        if leaf then some (.reset a.guess y .leaf (Reset.start v []))
        else some (.search a.guess (.ready y v none))
      | _ => none
  | .search k t => match Schedule.step t with
    | some u => some (.search k u)
    | none => match t with
      | .ready x v none => some (.reset k x .failed (Reset.start v []))
      | .ready x v (some a) => some (.read k {x with clock := 0} v a.z a.gone a.n
          (Recover.start x.clock a.twin a.side a.free))
      | _ => none
  | .read k x v z g n s => match Recover.step s with
    | some t => some (.read k x v z g n t)
    | none => some (.reset k {x with clock := s.clock} (.found z g n s.dict s.out)
        (Reset.start v s.reached))
  | .reset k x o s => match Reset.step s with
    | some t => some (.reset k x o t)
    | none => some (.done k x o)
  | .done .. => none

def Fits (b : Nat) : State → Prop
  | .setup x a => x.cells+Allowances.cells a+5 ≤ b
  | .search k t => ∃ n, k+n+5 ≤ b ∧ Schedule.Fits n t
  | .read k x v z g n s => k+x.cells+Limits.storage v+z+2*g.length+n+Recover.cells s+5 ≤ b
  | .reset k x o s => k+x.cells+o.cells+Reset.cells s+5 ≤ b
  | .done k x o => k+x.cells+o.cells+5 ≤ b

def recovery (p d k : Nat) := Recover.space p d (VertexCut.limit d k+1)

def space (p m d k : Nat) :=
  d+9*k+4+k+Schedule.space p m d k+recovery p d k+8

def time (p m d k c : Nat) :=
  Allowances.time k d+Schedule.time p m d k c (3*k+1)+
    Recover.time p d (VertexCut.limit d k+1)+Schedule.space p m d k+4

/-- Initial deletions all come from the terminal prefix. Consequently
the split point on the survivor tape is obtained by unary subtraction. -/
def Positioned (U : List (BitVec p)) (q : Nat) (Z V : List (BitVec p)) : Prop :=
  ∃ B, V = B ++ U.drop q ∧ B.length + Z.length = (U.take q).length ∧
    ids B = (ids (U.take q)).filter (fun x => decide (x ∉ ids Z))

theorem positioned (nd : (ids U).Nodup) (q : Nat) (s : Terminals.Stack) :
    Positioned U q (Survivors.gone U (U.take q) s) (Reply.live U q s) := by
  let W := U.take q
  let R := U.drop q
  have decomp : W ++ R = U := List.take_append_drop q U
  have dis : ∀ x ∈ R, x ∉ W := by
    have h : (ids W ++ ids R).Nodup := by
      rw [ids,ids,← List.map_append,decomp]; exact nd
    intro x hx m
    exact (List.nodup_append.mp h).2.2 _ (List.mem_map.mpr ⟨x,m,rfl⟩) _
      (List.mem_map.mpr ⟨x,hx,rfl⟩) rfl
  have z : Survivors.gone U W s = Survivors.gone W W s := by
    have empty : Survivors.gone R W s = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [Survivors.unmarked W s x (dis x hx)]
    unfold Survivors.gone at empty ⊢
    rw [← decomp,List.filter_append,empty,List.append_nil]
  have live : Survivors.survivors U W s = Survivors.survivors W W s ++ R := by
    have full : Survivors.survivors R W s = R := by
      apply List.filter_eq_self.mpr
      intro x hx
      simp [Survivors.unmarked W s x (dis x hx)]
    unfold Survivors.survivors at full ⊢
    rw [← decomp,List.filter_append,full]
  refine ⟨Survivors.survivors W W s,live,?_,?_⟩
  · rw [z]
    have len := (List.filter_append_perm (fun x => (Survivors.mark W s x.toNat).isNone) W).length_eq
    rw [List.length_append] at len
    rw [Nat.add_comm]
    have e : (fun x : BitVec p => !(Survivors.mark W s x.toNat).isNone) =
        (fun x => decide (Survivors.mark W s x.toNat ≠ none)) := by
      funext x
      cases Survivors.mark W s x.toNat <;> simp
    rw [e] at len
    exact len
  · rw [z]
    obtain ⟨gone,ok,_⟩ := Survivors.names W W s
    unfold ids
    rw [gone]
    exact ok

def Correct (U : List (BitVec p)) (q : Nat) (o : Output) (ans : Option (List Nat × (Nat → Bool))) : Prop :=
  match ans with
  | none => o = .failed
  | some (del,f) => ∃ Z V : List (BitVec p), ∃ bits,
      List.Sublist Z U ∧ List.Sublist V U ∧
      ids V = (ids U).filter (fun x => decide (x ∉ ids Z)) ∧
      Positioned U q Z V ∧
      o = .found Z.length (Dict.file Z) V.length (Dict.file V) bits ∧
      ids Z ++ Recover.decode (ids V) bits = del ∧ bits.map Prod.snd = (ids V).map f

theorem halt (k : Nat) (x : File) (o : Output) : step (.done k x o) = none := rfl

private theorem reset (k : Nat) (x : File) (o : Output) (j : Reset.State) {b : Nat}
    (ok : Fits b (.reset k x o j)) :
    Segment step (Fits b) (.reset k x o j) (Reset.time j+1) (.done k x o) ∧
    Fits b (.done k x o) := by
  rw [Fits] at ok
  exact ⟨Segment.stage (Reset.pass j) (State.reset k x o)
    (by intro y h; rw [Fits]; omega)
    (by intro x y e; simp only [step,e]) rfl,by rw [Fits]; omega⟩

private theorem initial (es : List (Row p w)) (U : List (BitVec p)) (k : Nat) :
    let x := file es U
    let d := U.length
    let K := space p es.length d k
    let v := Limits.pack k (Terminals.start (3*k+1))
    Segment step (Fits K) (start k x) (Allowances.time k d+1)
      (if d ≤ 3*k+1 then .reset k x .leaf (Reset.start v [])
       else .search k (.ready x v none)) := by
  dsimp only
  refine Segment.stage (Allowances.pass k U.length) (State.setup {(file es U) with count := 0})
    ?_ (by intro x y e; simp only [step,e]) ?_
  · intro y h
    have a : (file es U).cells ≤ Schedule.space p es.length U.length k := by
      rw [Schedule.file_size,Schedule.space]; omega
    rw [Fits,space]
    simp only [File.cells] at a ⊢
    omega
  · rw [step,Allowances.halt,Allowances.controller_eq]
    by_cases h : U.length ≤ 3*k+1
    · simp [Allowances.finish,file,h]
    · simp [Allowances.finish,file,h]

private theorem controller (k q : Nat) :
    Limits.storage (Limits.pack k (Terminals.start q)) ≤ 5*k+q+2 := by
  have h := Limits.bank_size k []
  simp only [Limits.storage,Limits.pack,Terminals.cells,Terminals.start,List.length_nil] at *
  omega

theorem leaf (es : List (Row p w)) (k : Nat) (h : U.length ≤ 3*k+1) :
    let x := file es U
    let K := space p es.length U.length k
    ∃ n ≤ Allowances.time k U.length+8*k+3,
      Segment step (Fits K) (start k x) n (.done k x .leaf) ∧ Fits K (.done k x .leaf) := by
  have a := initial es U k
  dsimp only at a
  rw [ite_eq_left h] at a
  let v := Limits.pack k (Terminals.start (3*k+1))
  have t := Reset.size v []
  have c : Limits.storage v ≤ 5*k+(3*k+1)+2 := controller _ _
  simp only [List.length_nil] at t
  have ok : Fits (space p es.length U.length k) (.reset k (file es U) .leaf (Reset.start v [])) := by
    rw [Fits,space,Schedule.space,Schedule.file_size,Output.cells]
    omega
  obtain ⟨b,f⟩ := reset _ _ _ _ ok
  refine ⟨_,?_,a.append b,f⟩
  have l : Reset.time (Reset.start v []) ≤ Reset.cells (Reset.start v []) := by
    unfold Reset.cells; omega
  change Allowances.time k U.length+1+(Reset.time (Reset.start v [])+1) ≤ _
  omega

private theorem recoveryBound {v d l : Nat} (p k : Nat)
    (hv : v ≤ d) (hl : l ≤ VertexCut.limit d k+1) :
    Recover.time p v l ≤ Recover.time p d (VertexCut.limit d k+1) ∧
    Recover.space p v l ≤ recovery p d k := by
  constructor
  · exact Nat.add_le_add_right (Nat.mul_le_mul hv (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _) _)) _
  · have a := Nat.mul_le_mul_right p hv
    have b := Nat.mul_le_mul_right (p+2) hl
    unfold recovery Recover.space
    omega

def tailTime (p m d k : Nat) :=
  Recover.time p d (VertexCut.limit d k+1)+Schedule.space p m d k+3

private theorem endSearch (es : List (Row p w)) (U : List (BitVec p)) (k : Nat)
    (v : Client.TrialState)
    (ok : Schedule.Fits (Schedule.space p es.length U.length k) (.ready (file es U) v none))
    (stop : Schedule.step (.ready (file es U) v none) = none) :
    let K := space p es.length U.length k
    let x := file es U
    ∃ n ≤ tailTime p es.length U.length k,
      Segment step (Fits K) (.search k (.ready x v none)) n (.done k x .failed) ∧
      Fits K (.done k x .failed) := by
  let B := Schedule.space p es.length U.length k
  let j := Reset.start v []
  have t : Reset.cells j+2 = Limits.storage v+2*0 := Reset.size v []
  have h : Fits (space p es.length U.length k) (.search k (.ready (file es U) v none)) :=
    ⟨B,by unfold B space; omega,ok⟩
  rw [Schedule.Fits,ticketSize] at ok
  have a : Fits (space p es.length U.length k) (.reset k (file es U) .failed j) := by
    rw [Fits,Output.cells,space]; omega
  obtain ⟨r,f⟩ := reset _ _ _ _ a
  refine ⟨_,?_,.next h ?_ r,f⟩
  · have : Reset.time j ≤ Reset.cells j := by unfold Reset.cells; omega
    unfold tailTime; omega
  · rw [step,stop]

private theorem finishRead (x : File) (k : Nat) (v : Client.TrialState) (a : Ticket) (bits : Tape)
    (R B K : Nat) (hx : x.clock = p)
    (ok : Schedule.Fits B (.ready x v (some a)))
    (room : k+B+R+8 ≤ K)
    (sz : Recover.cells (Recover.finish p a.twin a.side bits) ≤ R) :
    let o := Output.found a.z a.gone a.n a.twin bits
    let j := Reset.start v a.side
    Fits K (.reset k x o j) ∧ Reset.time j ≤ B := by
  have l := Reset.size v a.side
  simp only [Schedule.Fits,ticketSize,Ticket.cells] at ok
  simp only [Recover.cells,Recover.finish,List.length_nil] at sz
  simp only [Fits,Output.cells]
  have : Reset.time (Reset.start v a.side) ≤ Reset.cells (Reset.start v a.side) := by
    unfold Reset.cells; omega
  omega

private theorem read (x : File) (k : Nat) (v : Client.TrialState) (a : Ticket) (bits : Tape)
    (R B K l : Nat) (hx : x.clock = p)
    (ok : Schedule.Fits B (.ready x v (some a)))
    (stop : Schedule.step (.ready x v (some a)) = none)
    (room : k+B+R+8 ≤ K)
    (pass : Span Recover.step Recover.cells R (Recover.start p a.twin a.side a.free) l
      (Recover.finish p a.twin a.side bits)) :
    let o := Output.found a.z a.gone a.n a.twin bits
    ∃ n ≤ l+B+3, Segment step (Fits K) (.search k (.ready x v (some a))) n (.done k x o) ∧
      Fits K (.done k x o) := by
  let o := Output.found a.z a.gone a.n a.twin bits
  have h : Fits K (.search k (.ready x v (some a))) := ⟨B,by omega,ok⟩
  obtain ⟨last,cost⟩ := finishRead x k v a bits R B K hx ok room (pass.bound pass.run (Nat.le_refl _))
  obtain ⟨r,f⟩ := reset _ _ _ _ last
  have y := Segment.stage (g := step) (Q := Fits K) pass
    (State.read k {x with clock := 0} v a.z a.gone a.n)
    (by
      intro t m
      simp only [Schedule.Fits,ticketSize,Ticket.cells,File.cells] at ok
      simp only [Fits,File.cells]
      omega)
    (by intro x y e; simp only [step,e])
    (z := .reset k x o (Reset.start v a.side))
    (by subst p; rfl)
  refine ⟨_,by omega,.next h ?_ (y.append r),f⟩
  rw [step,stop]
  subst p
  rfl

set_option maxHeartbeats 800000 in
private theorem success {q : Nat} (es : List (Row p w)) (nd : (ids U).Nodup)
    (t : Terminals.State) (hit : t.pc = .hit)
    (len : t.stack.length = (ids (U.take q)).length)
    (ok : Schedule.Fits (Schedule.space p es.length U.length k) (Schedule.frame es U q k t))
    (stop : Schedule.step (Schedule.frame es U q k t) = none)
    {z : List Nat × (Nat → Bool)}
    (ans : Limits.client (Build.graph names es) (ids U) (ids (U.take q)) k t.stack = some z) :
    let K := space p es.length U.length k
    ∃ n o, n ≤ tailTime p es.length U.length k ∧
      Segment step (Fits K) (.search k (Schedule.frame es U q k t)) n (.done k (file es U) o) ∧
      Fits K (.done k (file es U) o) ∧ Correct U q o (some z) := by
  let x := file es U
  let v := Limits.pack k t
  let V := Reply.live U q t.stack
  let Z := Survivors.gone U (U.take q) t.stack
  let r := (Limits.bank k t.stack none).1
  let a := Attempt.receipt es U q t.stack r
  let B := Schedule.space p es.length U.length k
  let K := space p es.length U.length k
  simp only [Schedule.frame,hit,ite_true] at ok stop ⊢
  have h := Client.answer nd len ans
  unfold Client.Answer at h
  rw [Reply.route_eq nd (by simpa [ids] using len)] at h
  obtain ⟨_,_,_,l,bits,lim,_,trace,del,side⟩ := h
  have sv : List.Sublist V U := List.filter_sublist
  have sz : List.Sublist Z U := List.filter_sublist
  obtain ⟨rt,rs⟩ := recoveryBound p k sv.length_le lim
  have room : k+B+Recover.space p V.length l+8 ≤ K := by
    unfold K space B; omega
  obtain ⟨n,b,tr,f⟩ := read x k v a bits (Recover.space p V.length l) B K
    (Recover.time p V.length l) (p := p) rfl ok stop room trace
  refine ⟨n,_,?_,tr,f,?_⟩
  · unfold B at b
    unfold tailTime; omega
  · refine ⟨Z,V,bits,sz,sv,?_,positioned nd q t.stack,rfl,del,side⟩
    obtain ⟨gone,live,_⟩ := Survivors.names U (U.take q) t.stack
    unfold ids
    rw [show Z.map BitVec.toNat = _ from gone]
    exact live

/-- Execute the nonleaf branch, including setup, failed launches,
recovery on a hit and erasure of the last controller. -/
theorem split (es : List (Row p w)) (k : Nat) (nd : (ids U).Nodup)
    (large : 3*k+1 < U.length) :
    let W := ids (U.take (3*k+1))
    let res := TerminalSearch.run (Build.graph names es) (ids U) W k
    let K := space p es.length U.length k
    let x := file es U
    ∃ n o, n ≤ time p es.length U.length k res.1 ∧
      Segment step (Fits K) (start k x) n (.done k x o) ∧
      Fits K (.done k x o) ∧ Correct U (3*k+1) o res.2 := by
  let q := 3*k+1
  let W := ids (U.take q)
  let res := TerminalSearch.run (Build.graph names es) (ids U) W k
  let B := Schedule.space p es.length U.length k
  let K := space p es.length U.length k
  let x := file es U
  have size : (ids (U.take q)).length = q := by
    rw [ids,List.length_map,List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt large)
  have init := initial es U k
  dsimp only at init
  rw [ite_eq_right (Nat.not_le.mpr large)] at init
  obtain ⟨n,t,cost,r,ok,stop,h⟩ := Schedule.pass es q k nd
  have enter := r.embed (g := step) (Q := Fits K) (State.search k)
    (fun _ h => ⟨B,by unfold K B space; omega,h⟩) (by intro x y e; simp only [step,e])
  rw [size] at enter
  have pre := init.append enter
  have out : ∃ m o, m ≤ tailTime p es.length U.length k ∧
      Segment step (Fits K) (.search k (Schedule.frame es U q k t)) m (.done k x o) ∧
      Fits K (.done k x o) ∧ Correct U (3*k+1) o res.2 := by
    change (match res.2 with
      | none => t = ⟨.up,W.length,[]⟩
      | some z => t.pc = .hit ∧ t.stack.length = W.length ∧
        Limits.client (Build.graph names es) (ids U) W k t.stack = some z) at h
    cases e : res.2 <;> rw [e] at h
    · dsimp only at h
      subst t
      obtain ⟨m,b,f,z⟩ := endSearch es U k (Limits.pack k ⟨.up,W.length,[]⟩) ok stop
      exact ⟨m,.failed,b,f,z,rfl⟩
    · exact success es nd t h.1 h.2.1 ok stop h.2.2
  obtain ⟨m,o,mc,tr,f,z⟩ := out
  refine ⟨_,o,?_,pre.append tr,f,z⟩
  rw [size] at cost
  unfold time
  unfold tailTime at mc
  unfold q at cost
  omega

/-- The temporal and storage bounds apply to arbitrary evaluated
prefixes, including those which stop inside an augmenting path. -/
theorem prefixBound {x : File} {n m b : Nat} {o : Output} {u : State}
    (h : Segment step (Fits b) (start k x) n (.done k x o))
    (last : Fits b (.done k x o)) (r : Run step (start k x) m u) :
    m ≤ n ∧ Fits b u := by
  have le := (h.run.split (halt _ _ _) r).1
  exact ⟨le,h.prefixBound last r le⟩

end URMBitRun.Graph.Separate

#print axioms URMBitRun.Graph.Separate.step
#print axioms URMBitRun.Graph.Separate.positioned
#print axioms URMBitRun.Graph.Separate.Correct
#print axioms URMBitRun.Graph.Separate.halt
#print axioms URMBitRun.Graph.Separate.leaf
#print axioms URMBitRun.Graph.Separate.split
#print axioms URMBitRun.Graph.Separate.prefixBound
