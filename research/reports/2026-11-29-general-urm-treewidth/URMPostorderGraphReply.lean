import URMPostorderGraphCut
import URMPostorderGraphBridges
import URMPostorderGraphSurvivors
import URMPostorderGraphRecover

/-!
A passing terminal assignment. Identify the network at the physical
search input, the success bit at its exit, and both columns recovered
from a successful side. Length parameters on observers bound traces.
They are not supplied as counters to the machines.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Reply
open URMSeparator VertexCut Trial
open Links (flat)
variable {p w : Nat}

def ids (xs : List (BitVec p)) := xs.map BitVec.toNat

private theorem fits_id {v : Nat} {xs : List (BitVec p)} (h : v ∈ ids xs) : v < 2^p := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact x.isLt

theorem network_valid (adj : Nat → Nat → Bool) (U A C : List (BitVec p)) (r : Nat) :
    Residual.Valid p (network adj (ids U) (ids A) (ids C) r) := by
  intro e he
  simp only [network, free, protectedArcs, links, List.mem_append,List.mem_map,
    List.mem_flatMap,List.mem_filter,List.mem_replicate] at he
  rcases he with ⟨x,⟨hx,_⟩,rfl⟩|⟨e',m,_,rfl⟩
  · exact ⟨fits_id hx,fits_id hx⟩
  rcases m with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨x,⟨hx,_⟩,rfl⟩|⟨x,hx,y,⟨hy,_⟩,rfl⟩
  · exact ⟨Residual.source_ok _,fits_id hx⟩
  · exact ⟨fits_id hx,Residual.sink_ok _⟩
  · exact ⟨fits_id hx,fits_id hx⟩
  · exact ⟨fits_id hx,fits_id hy⟩

def route (U : List (BitVec p)) (s : Terminals.Stack) :=
  (Survivors.eval (Survivors.time p U.length s.length)
    (Survivors.start p U.length (Dict.file U) s)).out

def ports (p : Nat) (b : Survivors.Bank) :=
  Bridges.prepare p b.left b.right b.live b.a b.c b.terminal

def terminals (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) :=
  Survivors.side (U.take q) s

def live (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) :=
  Survivors.survivors U (U.take q) s

def input (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) (r : Nat) :=
  let V := live U q s
  let a := ids (terminals U q s true)
  let c := ids (terminals U q s false)
  let b := ports p (route U s)
  let suffix := Copies.output p r (links (Build.graph names es) (ids V)).length
    (Copies.linkTape es V) []
  let mid := Copies.output p r (Copies.terminals (ids V) a c).length b.1 suffix
  Copies.output p 0 (free (ids V) a c).length b.2 mid

def arcs (es : List (Row p w)) (U : List (BitVec p)) (q : Nat) (s : Terminals.Stack) (r : Nat) :=
  network (Build.graph names es) (ids (live U q s))
    (ids (terminals U q s true)) (ids (terminals U q s false)) r

variable {U : List (BitVec p)} {q : Nat} {s : Terminals.Stack}

theorem route_eq (nd : (ids U).Nodup) (len : s.length = (U.take q).length) :
    route U s = Survivors.result U (U.take q) s := by
  rw [route,Survivors.eval_prefix U q nd len]
  rfl

theorem input_eq (es : List (Row p w)) (r : Nat) (nd : (ids U).Nodup)
    (len : s.length = (U.take q).length) :
    input es U q s r = flat p (arcs es U q s r) := by
  rw [input, route_eq nd len]
  exact Bridges.network_pass es (live U q s) (terminals U q s true) (terminals U q s false) r

/-- Exact halted bit, and the reached words for the recovery pass. -/
theorem cut (es : List (Row p w)) (r : Nat) (nd : (ids U).Nodup)
    (len : s.length = (U.take q).length) :
    let E := arcs es U q s r
    let z := Flow.decideCut E .source .sink r
    let c := Bridges.Clocks.finish p
    let bit := Limits.cut (Build.graph names es) (ids U) (ids (U.take q)) s r
    z.isSome = bit ∧
      ∃ m ≤ Residual.time p E.length r,
        Run Residual.step (Residual.initial p r (input es U q s r) c.source c.sink) m
          (Port.State.ready c.node (.done bit (Residual.words p (z.getD [])))) := by
  dsimp only
  have eq := Survivors.cut_eq (Build.graph names es) U (U.take q) s r
  rw [VertexCut.search,Option.isSome_map] at eq
  refine ⟨eq,?_⟩
  rw [input_eq es r nd len,ids,ids,← eq]
  exact Residual.pass (network_valid _ (live U q s)
    (terminals U q s true) (terminals U q s false) r) r

theorem recover (es : List (Row p w)) (r : Nat) (nd : (ids U).Nodup)
    (len : s.length = (U.take q).length) (xs : List Node)
    (h : Flow.decideCut (arcs es U q s r) .source .sink r = some xs) :
    let b := route U s
    let V := live U q s
    let A := ids (terminals U q s true)
    let C := ids (terminals U q s false)
    let start := Recover.start p b.twin (Residual.words p xs) b.free
    let out := (Recover.eval (Recover.time p V.length xs.length) start).out
    xs.length ≤ (arcs es U q s r).length+1 ∧
    (VertexCut.search (Build.graph names es) (ids V) A C r).map
      (fun y => (y.1,(ids V).map y.2)) = some (Recover.decode (ids V) out,out.map Prod.snd) := by
  obtain ⟨ok,bound⟩ := (Residual.complete (network_valid (Build.graph names es)
    (live U q s) (terminals U q s true) (terminals U q s false) r) r).2 xs h
  dsimp only
  rw [route_eq nd len,Survivors.free_eq]
  exact ⟨bound,Recover.search_eq _ (live U q s) _ _ r xs ok h⟩

end URMBitRun.Graph.Reply

#print axioms URMBitRun.Graph.Reply.network_valid
#print axioms URMBitRun.Graph.Reply.route_eq
#print axioms URMBitRun.Graph.Reply.input_eq
#print axioms URMBitRun.Graph.Reply.cut
#print axioms URMBitRun.Graph.Reply.recover
