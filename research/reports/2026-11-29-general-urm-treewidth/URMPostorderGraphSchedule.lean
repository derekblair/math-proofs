import URMPostorderGraphAttempt

/-!
Terminal enumeration with tape preparation, cut and cleanup on each
admissible trial. The active state keeps only the five counter stacks
which have not been lent to the trial. A hit parks the recovery input.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Schedule
open URMSeparator Terminals
open Preparation (File file)
open Reply (ids)
variable {p w k q : Nat} {U : List (BitVec p)} {es : List (Row p w)}

structure Rest where
  excess : Nat
  left : Limits.Counter
  right : Limits.Counter

def park (b : Limits.Bank) : Rest := ⟨(b none).2,b (some true),b (some false)⟩

def restore (a : Rest) (r : Nat) : Limits.Bank
  | none => (r,a.excess)
  | some true => a.left
  | some false => a.right

theorem restored (b : Limits.Bank) : restore (park b) (b none).1 = b := by
  funext c
  rcases c with _ | (_ | _) <;> rfl

inductive Stage where
  | ready (x : File) (v : Client.TrialState) (o : Option Ticket)
  | active (a : Rest) (t : Attempt.State)

def resume (x : File) (s : Stack) (r : Nat) (o : Option Ticket) (a : Rest) :=
  Stage.ready x (⟨if o.isSome then .hit else .up,0,s⟩,restore a r) o

def step : Stage → Option Stage
  | .ready x v _ =>
    if Client.ask v then
      some (.active (park v.2) (.prep (Preparation.start x v.1.stack (v.2 none).1)))
    else (Client.resumeTrial v false).map fun y => .ready x y none
  | .active a t => match Attempt.step t with
    | some u => some (.active a u)
    | none => match t with
      | .done x s r o => some (resume x s r o a)
      | _ => none

def Rest.cells (a : Rest) := a.excess+a.left.1+a.left.2+a.right.1+a.right.2

def Fits (b : Nat) : Stage → Prop
  | .ready x v o => x.cells+Limits.storage v+ticketSize o+2 ≤ b
  | .active a t => ∃ n, a.cells+n+2 ≤ b ∧ Attempt.Fits n t

def space (p m d k : Nat) :=
  (p+m+2*(m*p)+d+2*(d*p))+(5*k+3*d+2)+Attempt.space p m d k+2

def time (p m d k c q : Nat) :=
  3*c+q+c*(Attempt.time p m d k+1)

def frame (es : List (Row p w)) (U : List (BitVec p)) (q k : Nat) (t : State) :=
  Stage.ready (file es U) (Limits.pack k t)
    (if t.pc = .hit then some (Attempt.receipt es U q t.stack (Limits.bank k t.stack none).1)
     else none)

theorem file_size (es : List (Row p w)) (U : List (BitVec p)) :
    (file es U).cells = p+es.length+2*(es.length*p)+U.length+2*(U.length*p) := by
  simp only [File.cells,file,Weave.endpoints,Query.tape_length,Dict.length_file]

private theorem idle (es : List (Row p w)) (U : List (BitVec p)) (q k : Nat) (t : State)
    (len : t.todo+t.stack.length = (ids (U.take q)).length) (miss : t.pc ≠ .hit) :
    Fits (space p es.length U.length k) (frame es U q k t) := by
  have le := (List.take_sublist q U).length_le
  rw [ids,List.length_map] at len
  have b := Limits.bank_size k t.stack
  simp only [frame,ite_eq_right miss,Fits,file_size,Limits.storage,Limits.pack,cells,ticketSize,space]
  omega

private theorem rejected {s t : State} (e : Terminals.step false s = some t) : t.pc ≠ .hit := by
  unfold Terminals.step at e
  split at e <;> simp_all <;> subst t <;> simp

private theorem act {s t : State} (nd : (ids U).Nodup)
    (len : s.todo+s.stack.length = (ids (U.take q)).length)
    (e : drive (Limits.client (Build.graph names es) (ids U) (ids (U.take q)) k) s = some t) :
    let P := Fits (space p es.length U.length k)
    ∃ n ≤ 1+offers s*(Attempt.time p es.length U.length k+1),
      Segment step P (frame es U q k s) n (frame es U q k t) ∧ P (frame es U q k t) := by
  have sub : List.Sublist (ids (U.take q)) (ids U) := (List.take_sublist q U).map _
  obtain ⟨a,b⟩ := Limits.advance nd (nd.sublist sub) sub.subset len e
  have miss : s.pc ≠ .hit := by
    intro h
    obtain ⟨pc,i,u⟩ := s
    change pc = .hit at h
    subst pc
    contradiction
  have startOK := idle es U q k s len miss
  change Client.resumeTrial (Limits.pack k s) (if Client.ask (Limits.pack k s) then
    Client.oracle es U q s.stack (Limits.bank k s.stack none).1 else false) = _ at a
  cases guard : Client.ask (Limits.pack k s) with
  | false =>
    rw [guard] at a
    have no : t.pc ≠ .hit := by
      obtain ⟨y,f,h⟩ := Option.map_eq_some_iff.mp a
      have eq : y = t := congrArg Prod.fst h
      exact eq ▸ rejected f
    refine ⟨1,by omega,.next startOK ?_ (.nil _),idle es U q k t b no⟩
    rw [frame,step,guard,ite_eq_right (by decide)]
    rw [show Client.resumeTrial (Limits.pack k s) false = _ from a]
    simp only [Option.map_some,frame,ite_eq_right no]
  | true =>
    have one : offers s = 1 := eq_of_beq (Bool.and_eq_true _ _ |>.mp guard).1
    obtain ⟨u,rfl⟩ : ∃ u, s = ⟨.down,0,u⟩ := by
      obtain ⟨pc,i,u⟩ := s
      cases pc <;> cases i <;> first | exact ⟨u,rfl⟩ | contradiction
    let bank := Limits.bank k u
    let r := (bank none).1
    let x := file es U
    let B := Attempt.space p es.length U.length k
    let K := space p es.length U.length k
    let o := Attempt.result es U q u r
    let y := Attempt.State.done x u r o
    have length : u.length = (U.take q).length := by simpa [ids] using len
    have le : r ≤ k := Nat.sub_le _ _
    obtain ⟨n,cost,tr,last⟩ := Attempt.pass es nd length le
    have bankFits : (park bank).cells+B+2 ≤ K := by
      have l := (List.take_sublist q U).length_le
      have m := Limits.bank_size k u
      change Limits.amount bank none+Limits.amount bank (some true)+Limits.amount bank (some false)
        ≤ 5*k+u.length at m
      simp only [Limits.amount] at m
      simp only [Rest.cells,park,K,space,B]
      omega
    have inner := tr.embed (g := step) (Q := Fits K) (Stage.active (park bank))
      (fun _ h => ⟨B,bankFits,h⟩) (by intro x y e; simp only [step,e])
    have done : Fits K (.active (park bank) y) := ⟨B,bankFits,last⟩
    have out : frame es U q k t = resume x u r o (park bank) := by
      rw [guard] at a
      change some (Limits.pack k ⟨if Client.oracle es U q u r then .hit else .up,0,u⟩) =
        some (Limits.pack k t) at a
      have eq := congrArg Prod.fst (Option.some.inj a)
      dsimp only [Limits.pack] at eq
      subst t
      unfold resume r
      rw [restored]
      unfold o Attempt.result r
      cases result : Client.oracle es U q u (bank none).1 <;> rfl
    have post : Fits K (resume x u r o (park bank)) := by
      change Attempt.held x u r o+3 ≤ B at last
      unfold Attempt.held r at last
      unfold resume r
      rw [restored]
      simp only [Fits,Limits.storage,cells,Limits.amount]
      simp only [Rest.cells,park] at bankFits
      omega
    rw [out]
    refine ⟨n+1+1,by rw [one,Nat.one_mul]; omega,
      .next startOK ?_ (inner.append (.next done rfl (.nil _))),post⟩
    rw [frame,step,guard,ite_eq_left rfl]
    rfl

private theorem lift {n c : Nat} {s t : State} (nd : (ids U).Nodup)
    (tr : Trace (Limits.client (Build.graph names es) (ids U) (ids (U.take q)) k) s n t c)
    (len : s.todo+s.stack.length = (ids (U.take q)).length)
    (ok : Fits (space p es.length U.length k) (frame es U q k s)) :
    let P := Fits (space p es.length U.length k)
    ∃ m ≤ n+c*(Attempt.time p es.length U.length k+1),
      Segment step P (frame es U q k s) m (frame es U q k t) ∧ P (frame es U q k t) ∧
      t.todo+t.stack.length = (ids (U.take q)).length := by
  induction tr with
  | nil => exact ⟨0,Nat.zero_le _,.nil _,ok,len⟩
  | next e _ ih =>
    obtain ⟨m,mc,a,b⟩ := act nd len e
    have sub : List.Sublist (ids (U.take q)) (ids U) := (List.take_sublist q U).map _
    obtain ⟨i,ic,g,h,l⟩ := ih (Limits.advance nd (nd.sublist sub) sub.subset len e).2 b
    refine ⟨m+i,?_,a.append g,h,l⟩
    rw [Nat.add_mul]
    omega

theorem pass (es : List (Row p w)) (q k : Nat) (nd : (ids U).Nodup) :
    let W := ids (U.take q)
    let adj := Build.graph names es
    let res := TerminalSearch.run adj (ids U) W k
    let P := Fits (space p es.length U.length k)
    ∃ n t, n+2 ≤ time p es.length U.length k res.1 W.length ∧
      Segment step P (.ready (file es U) (Limits.pack k (start W.length)) none)
        n (frame es U q k t) ∧ P (frame es U q k t) ∧
      step (frame es U q k t) = none ∧
      match res.2 with
      | none => t = ⟨.up,W.length,[]⟩
      | some z => t.pc = .hit ∧ t.stack.length = W.length ∧
          Limits.client adj (ids U) W k t.stack = some z := by
  obtain ⟨n,t,tr,b,out⟩ :=
    Terminals.search (Build.graph names es) (ids U) (ids (U.take q)) k
  obtain ⟨m,le,h,ok,len⟩ := lift (es := es) (q := q) (k := k) nd tr rfl
    (idle _ _ _ _ _ rfl (by simp [start]))
  dsimp only
  refine ⟨m,t,by unfold time; omega,h,ok,?_,?_⟩
  · cases e : (TerminalSearch.run (Build.graph names es) (ids U) (ids (U.take q)) k).2 <;>
      rw [e] at out
    · rw [out.1]; rfl
    · obtain ⟨v,rfl,_⟩ := out
      rfl
  · cases e : (TerminalSearch.run (Build.graph names es) (ids U) (ids (U.take q)) k).2 <;>
      rw [e] at out
    · exact out.1
    · obtain ⟨v,rfl,hv⟩ := out
      exact ⟨rfl,by simpa using len,hv⟩

end URMBitRun.Graph.Schedule

#print axioms URMBitRun.Graph.Schedule.step
#print axioms URMBitRun.Graph.Schedule.restored
#print axioms URMBitRun.Graph.Schedule.Fits
#print axioms URMBitRun.Graph.Schedule.pass
