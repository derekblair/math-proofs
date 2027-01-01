import URMPostorderGraphAllowances
import URMPostorderGraphReply

/-!
Suspend enumeration at admissible assignments. Resume it on the
actual halt of the residual machine, retaining the successful side.
Network preparation is a separate interface: the launch transition
takes its output as one supplied input. The time here counts controller
steps, launches and residual transitions, not making that input.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Client
open URMSeparator Terminals
open Reply (ids arcs)
variable {p w q k r : Nat} {es : List (Row p w)} {U : List (BitVec p)}

abbrev TrialState := Terminals.State × Limits.Bank
abbrev Machine := Port.State Residual.Code

inductive Control where
  | ready (v : TrialState) (side : Links.Tape)
  | busy (v : TrialState) (s : Machine)

def ask (v : TrialState) := offers v.1 == 1 && Limits.allowed v.2

def resumeTrial (v : TrialState) (yes : Bool) : Option TrialState :=
  (Terminals.step yes v.1).map fun t => (t,Limits.update v.1 v.2)

def controller (prepare : Stack → Nat → Machine) : Control → Option Control
  | .ready v _ =>
    if ask v then some (.busy v (prepare v.1.stack (v.2 none).1))
    else (resumeTrial v false).map fun t => .ready t []
  | .busy v s =>
    match Residual.step s with
    | some t => some (.busy v t)
    | none =>
      match s with
      | .ready _ (.done yes side) => (resumeTrial v yes).map fun t => .ready t side
      | _ => none

def prepare (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Stack) (r : Nat) :=
  let c := Bridges.Clocks.finish p
  Residual.initial p r (Reply.input es U q s r) c.source c.sink

def oracle (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) :=
  Limits.cut (Build.graph names es) (ids U) (ids (U.take q))

def side (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Stack) (r : Nat) :=
  Residual.words p ((Flow.decideCut (arcs es U q s r) .source .sink r).getD [])

def frame (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (v : TrialState) :=
  Control.ready v (if v.1.pc = .hit then side es U q v.1.stack (v.2 none).1 else [])

def budget (p d k : Nat) := Residual.time p (VertexCut.limit d k) k

private theorem fits (U : List (BitVec p)) (q : Nat) (s : Stack) (b : Bool) :
    (ids (Reply.terminals U q s b)).length ≤ (ids (Reply.live U q s)).length := by
  simp only [ids,List.length_map,Reply.terminals,Reply.live,Survivors.side,Survivors.survivors]
  apply List.Sublist.length_le
  refine List.Sublist.trans ?_ (List.Sublist.filter _ (List.take_sublist q U))
  let f := fun x : BitVec p => decide (Survivors.mark (U.take q) s x.toNat = some b)
  let g := fun x : BitVec p => decide (Survivors.mark (U.take q) s x.toNat ≠ none)
  have eq : ((U.take q).filter g).filter f = (U.take q).filter f := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    cases e : Survivors.mark (U.take q) s x.toNat <;> simp [f,g,e]
  have z := List.filter_sublist (p := f) (l := (U.take q).filter g)
  rw [eq] at z
  exact z

theorem limit (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Stack)
    (h : r ≤ k) : (arcs es U q s r).length ≤ VertexCut.limit U.length k := by
  apply Nat.le_trans (VertexCut.network_bound _ _ _ _ _ (fits U q s true) (fits U q s false))
  have b : (ids (Reply.live U q s)).length ≤ U.length := by
    rw [ids,List.length_map]; exact List.length_filter_le _ _
  exact Nat.add_le_add b (Nat.mul_le_mul (Nat.succ_le_succ h)
    (Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul b b)))

theorem bound (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Stack)
    (h : r ≤ k) : Residual.time p (arcs es U q s r).length r ≤ budget p U.length k := by
  have b := limit es U q s h
  have m : Residual.allowance (arcs es U q s r).length ≤
      Residual.allowance (VertexCut.limit U.length k) :=
    Nat.add_le_add_right (Nat.mul_le_mul b (by omega)) _
  unfold budget Residual.time Residual.bill
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul (Nat.succ_le_succ h)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ b) m)
      (Nat.mul_le_mul b (by omega))) (Nat.mul_le_mul_left _ b)) _

private theorem inside {u v : Machine} {m : Nat} (a : TrialState) (f : Stack → Nat → Machine)
    (h : Run Residual.step u m v) :
    Run (controller f) (.busy a u) m (.busy a v) := by
  induction h with
  | nil => exact .nil _
  | next e _ ih => exact .next (by unfold controller; dsimp only; rw [e]) ih

private theorem miss {s t : Terminals.State} (e : Terminals.step false s = some t) :
    t.pc ≠ .hit := by
  unfold Terminals.step at e
  split at e <;> simp_all <;> subst t <;> simp

private theorem launch {s t : Terminals.State} (nd : (ids U).Nodup)
    (size : s.todo+s.stack.length = (U.take q).length)
    (h : Limits.machine (oracle es U q) (Limits.pack k s) = some (Limits.pack k t)) :
    ∃ m ≤ 1+offers s*(budget p U.length k + 1),
      Run (controller (prepare es U q)) (frame es U q (Limits.pack k s)) m
        (frame es U q (Limits.pack k t)) := by
  change resumeTrial (Limits.pack k s) (if ask (Limits.pack k s) then
    oracle es U q s.stack (Limits.bank k s.stack none).1 else false) = _ at h
  cases guard : ask (Limits.pack k s) with
  | false =>
    rw [guard] at h
    have ht := h
    obtain ⟨y,e,eq⟩ := Option.map_eq_some_iff.mp ht
    have eqs := congrArg Prod.fst eq
    dsimp only [Limits.pack] at eqs
    subst t
    have nh := miss e
    refine ⟨1,by omega,.one ?_⟩
    rw [frame,controller,guard,ite_eq_right (by decide)]
    rw [show resumeTrial (Limits.pack k s) false = _ from h]
    simp [frame,Limits.pack,nh]
  | true =>
    have off := (Bool.and_eq_true _ _ |>.mp guard).1
    have one : offers s = 1 := eq_of_beq off
    obtain ⟨w,hs⟩ : ∃ w, s = ⟨.down,0,w⟩ := by
      obtain ⟨pc,n,w⟩ := s
      cases pc <;> cases n <;> first | exact ⟨w,rfl⟩ | contradiction
    subst s
    let r := (Limits.bank k w none).1
    have le : r ≤ k := Nat.sub_le _ _
    obtain ⟨bit,m,cost,run⟩ := Reply.cut es r nd (s := w) (q := q) (by simpa using size)
    have upper := Nat.le_trans cost (bound es U q w le)
    rw [guard] at h
    let v := Limits.pack k ⟨.down,0,w⟩
    have ret : resumeTrial v (oracle es U q w r) = some (Limits.pack k t) := h
    have eq := Option.map_eq_some_iff.mp ret
    have out : frame es U q (Limits.pack k t) =
        .ready (Limits.pack k t) (side es U q w r) := by
      obtain ⟨y,hy,ey⟩ := eq
      have same := congrArg Prod.fst ey
      dsimp only [Limits.pack] at same
      subst t
      change some ⟨if oracle es U q w r then .hit else .up,0,w⟩ = some y at hy
      cases Option.some.inj hy
      change _ = oracle es U q w r at bit
      cases a : oracle es U q w r with
      | true => rfl
      | false =>
        rw [a,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at bit
        simp [frame,Limits.pack,side,bit,Residual.words]
    have inner := inside v (prepare es U q) run
    refine ⟨m+1+1,by rw [one,Nat.one_mul]; omega,?_⟩
    rw [out]
    refine .next ?_ (inner.append (.one ?_))
    · rw [frame,controller,guard,ite_eq_left rfl]
      rfl
    · change controller (prepare es U q) (.busy v (.ready (p+2)
        (.done (oracle es U q w r) (side es U q w r)))) = _
      simp only [controller,Residual.step,Port.step,Residual.dispatch,ret,Option.map_some]


private theorem lift {n c : Nat} {s t : Terminals.State}
    (nd : (ids U).Nodup)
    (tr : Trace (Limits.client (Build.graph names es) (ids U) (ids (U.take q)) k) s n t c)
    (size : s.todo + s.stack.length = (ids (U.take q)).length) :
    ∃ m ≤ n+c*(budget p U.length k+1),
      Run (controller (prepare es U q)) (frame es U q (Limits.pack k s)) m
        (frame es U q (Limits.pack k t)) := by
  have sub : List.Sublist (ids (U.take q)) (ids U) := (List.take_sublist q U).map _
  induction tr with
  | nil => exact ⟨0,Nat.zero_le _,.nil _⟩
  | next e _ ih =>
    obtain ⟨a,b⟩ := Limits.advance nd (nd.sublist sub) sub.subset size e
    obtain ⟨m,le,first⟩ := launch (es := es) (q := q) nd (by simpa [ids] using size) a
    obtain ⟨j,cost,rest⟩ := ih b
    refine ⟨m+j,?_,first.append rest⟩
    rw [Nat.add_mul]
    omega

private theorem positions {α : Type} {f : Stack → Option α} {s t : Terminals.State}
    {n : Nat} (h : Run (drive f) s n t) :
    t.todo + t.stack.length = s.todo + s.stack.length := by
  induction h with
  | nil => rfl
  | next e _ ih =>
    rw [ih]
    unfold drive at e
    split at e <;> exact conservation _ _ _ e

/-- Count control, launch and residual transitions over the actual
trial schedule. A successful return retains both assignment and side. -/
theorem schedule (es : List (Row p w)) (k q : Nat) (nd : (ids U).Nodup) :
    let V := ids U
    let W := ids (U.take q)
    let adj := Build.graph names es
    let res := TerminalSearch.run adj V W k
    let service := controller (prepare es U q)
    ∃ n t,
      n+2 ≤ 3*res.1+W.length+res.1*(budget p U.length k+1) ∧
      Run service (.ready (Limits.pack k (start W.length)) []) n
        (frame es U q (Limits.pack k t)) ∧
      service (frame es U q (Limits.pack k t)) = none ∧
      match res.2 with
      | none => t = ⟨.up,W.length,[]⟩
      | some z => t.pc = .hit ∧ t.stack.length = W.length ∧
          Limits.client adj V W k t.stack = some z := by
  obtain ⟨n,t,tr,b,out⟩ :=
    Terminals.search (Build.graph names es) (ids U) (ids (U.take q)) k
  have size := positions tr.run
  obtain ⟨m,le,h⟩ := lift (es := es) (q := q) (k := k) nd tr rfl
  dsimp only
  refine ⟨m,t,by omega,h,?_,?_⟩
  · cases res : (TerminalSearch.run (Build.graph names es) (ids U) (ids (U.take q)) k).2 <;>
      rw [res] at out
    · rw [out.1]; rfl
    · obtain ⟨v,rfl,_⟩ := out
      rfl
  · cases res : (TerminalSearch.run (Build.graph names es) (ids U) (ids (U.take q)) k).2 <;>
      rw [res] at out
    · exact out.1
    · obtain ⟨v,rfl,hv⟩ := out
      exact ⟨rfl,by simpa using size,hv⟩

end URMBitRun.Graph.Client

#print axioms URMBitRun.Graph.Client.controller
#print axioms URMBitRun.Graph.Client.limit
#print axioms URMBitRun.Graph.Client.bound
#print axioms URMBitRun.Graph.Client.schedule
