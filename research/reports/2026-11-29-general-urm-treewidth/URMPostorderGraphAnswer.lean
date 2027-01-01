import URMPostorderGraphAllowances
import URMPostorderGraphClient
import URMPostorderGraphSpace

/-!
The nonleaf separator call. Use the setup output as the initial bank
and recover the deletion and side of the first successful assignment
from its saved stack and reached tape. The preparation interface at a
launch is the one in Client. Trace bounds are charged separately.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Client
open URMSeparator Terminals
open Reply (ids arcs live terminals route)
variable {p w q k r : Nat} {es : List (Row p w)} {U : List (BitVec p)} {s : Stack}

theorem storage {m : Nat} {v : Machine} (nd : (ids U).Nodup)
    (len : s.length = (U.take q).length) (le : r ≤ k)
    (run : Run Residual.step (prepare es U q s r) m v) :
    Residual.Stored (Residual.data p (VertexCut.limit U.length k) k +
      2*budget p U.length k) v := by
  rw [prepare,Reply.input_eq es r nd len] at run
  have ok := Reply.network_valid (Build.graph names es) (live U q s)
    (terminals U q s true) (terminals U q s false) r
  apply (Residual.peak ok run).more
  have upper := limit es U q s le
  have size : Residual.data p (arcs es U q s r).length r ≤
      Residual.data p (VertexCut.limit U.length k) k := by
    have := Nat.mul_le_mul_left (2*(p+2)) upper
    unfold Residual.data
    omega
  exact Nat.add_le_add size (Nat.mul_le_mul_left _ (bound es U q s le))

/-- The names removed by the assignment come first, in dictionary order.
The color is read on the entire remaining dictionary, including extra deletions. -/
def Answer (U : List (BitVec p)) (q k : Nat) (s : Stack) (tape : Links.Tape)
    (z : List Nat × (Nat → Bool)) : Prop :=
  let b := route U s
  let V := live U q s
  let Z := Survivors.gone U (U.take q) s
  b.gone = Dict.file Z ∧ b.z = Z.length ∧ b.twin = Dict.file V ∧
  ∃ l out, l ≤ VertexCut.limit U.length k + 1 ∧ tape.length = l*(p+2) ∧
    Span Recover.step Recover.cells (Recover.space p V.length l)
      (Recover.start p b.twin tape b.free) (Recover.time p V.length l)
      (Recover.finish p b.twin tape out) ∧
    ids Z ++ Recover.decode (ids V) out = z.1 ∧ out.map Prod.snd = (ids V).map z.2

private theorem unpack {z : List Nat × (Nat → Bool)} (nd : (ids U).Nodup)
    (len : s.length = (ids (U.take q)).length)
    (h : Limits.client (Build.graph names es) (ids U) (ids (U.take q)) k s = some z) :
    let r := (Limits.bank k s none).1
    ∃ y, VertexCut.search (Build.graph names es) (ids (live U q s))
        (ids (terminals U q s true)) (ids (terminals U q s false)) r = some y ∧
      z = (ids (Survivors.gone U (U.take q) s) ++ y.1,y.2) := by
  let m := decode (ids (U.take q)) s
  let Z := Limits.deleted (ids U) m
  let a := fun b => (ids (U.take q)).filter fun x => decide (m x = some b)
  let V := (ids U).filter fun x => decide (x ∉ Z)
  let adj := Build.graph names es
  change (if Z.length ≤ k ∧ (a true).length ≤ 2*k ∧ (a false).length ≤ 2*k then
    match VertexCut.search adj V (a true) (a false) (k-Z.length) with
    | none => none
    | some (extra,f) => some (Z ++ extra,f)
    else none) = some z at h
  have sub : List.Sublist (ids (U.take q)) (ids U) := (List.take_sublist q U).map _
  have rem : (Limits.bank k s none).1 = k-Z.length := by
    have e : Z.length = s.count none := Limits.count_deleted nd (nd.sublist sub) sub.subset s len
    rw [e]; rfl
  obtain ⟨d,v,c⟩ := Survivors.names U (U.take q) s
  dsimp only [ids,live,terminals]
  rw [rem,v,c,c,d]
  split at h
  · cases e : VertexCut.search adj V (a true) (a false) (k-Z.length) with
    | none => rw [e] at h; contradiction
    | some y =>
      rw [e] at h
      exact ⟨y,e,(Option.some.inj h).symm⟩
  · contradiction

theorem answer {z : List Nat × (Nat → Bool)} (nd : (ids U).Nodup)
    (len : s.length = (ids (U.take q)).length)
    (h : Limits.client (Build.graph names es) (ids U) (ids (U.take q)) k s = some z) :
    Answer U q k s (side es U q s (Limits.bank k s none).1) z := by
  let r := (Limits.bank k s none).1
  let adj := Build.graph names es
  let V := live U q s
  let A := ids (terminals U q s true)
  let C := ids (terminals U q s false)
  obtain ⟨y,e,rfl⟩ := unpack nd len h
  rw [VertexCut.search] at e
  obtain ⟨xs,found,hy⟩ := Option.map_eq_some_iff.mp e
  change Flow.decideCut (arcs es U q s r) .source .sink r = some xs at found
  have le : r ≤ k := Nat.sub_le _ _
  obtain ⟨ok,b⟩ := (Residual.complete (Reply.network_valid adj V
    (terminals U q s true) (terminals U q s false) r) r).2 xs found
  have length : s.length = (U.take q).length := by simpa [ids] using len
  unfold Answer side
  rw [found,Reply.route_eq nd length]
  refine ⟨rfl,rfl,rfl,xs.length,Recover.results (ids V) A C xs,
    Nat.le_trans b (Nat.succ_le_succ (limit es U q s le)),Residual.length _,?_,?_,?_⟩
  · rw [Survivors.free_eq]
    exact Recover.pass V A C xs ok
  · rw [Recover.decode_results,← hy]
  · rw [Recover.side_results,← hy]

/-- The nonleaf branch, with a separate charge for setup, control and
the recovery scan. Supply each network through the preparation interface. -/
theorem split (es : List (Row p w)) (k : Nat) (nd : (ids U).Nodup)
    (large : 3*k+1 < U.length) :
    let q := 3*k+1
    let W := ids (U.take q)
    let setup := Allowances.finish k U.length
    let res := TerminalSearch.run (Build.graph names es) (ids U) W k
    let service := controller (prepare es U q)
    Span Allowances.step Allowances.cells (U.length+9*k+4) (Allowances.start k U.length)
      (Allowances.time k U.length) setup ∧ setup.pc = .done false ∧
    ∃ n t tape, n+2 ≤ 3*res.1+q+res.1*(budget p U.length k+1) ∧
      Run service (.ready (Allowances.controller setup) []) n (.ready (Limits.pack k t) tape) ∧
      service (.ready (Limits.pack k t) tape) = none ∧
      match res.2 with
      | none => t = ⟨.up,q,[]⟩ ∧ tape = []
      | some z => t.pc = .hit ∧ t.stack.length = q ∧ Answer U q k t.stack tape z := by
  dsimp only
  have h := (Allowances.split_iff k U.length).mpr large
  refine ⟨Allowances.pass _ _,h,?_⟩
  let q := 3*k+1
  have eq : (ids (U.take q)).length = q := by
    rw [ids,List.length_map,List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt large)
  have beginEq : Allowances.controller (Allowances.finish k U.length) =
      Limits.pack k (start (ids (U.take q)).length) := by
    rw [Allowances.launch k U h,ids,List.length_map]
  obtain ⟨n,t,cost,run,halt,result⟩ := schedule es k q nd
  rw [← beginEq] at run
  rw [eq] at cost
  refine ⟨n,t,_,cost,run,halt,?_⟩
  cases a : (TerminalSearch.run (Build.graph names es) (ids U) (ids (U.take q)) k).2 <;>
    rw [a] at result
  · dsimp only at result
    rw [eq] at result
    subst t
    exact ⟨rfl,rfl⟩
  · obtain ⟨hit,len,trial⟩ := result
    refine ⟨hit,len.trans eq,?_⟩
    simp only [Limits.pack,hit,ite_true]
    exact answer nd len trial

end URMBitRun.Graph.Client

#print axioms URMBitRun.Graph.Client.storage
#print axioms URMBitRun.Graph.Client.Answer
#print axioms URMBitRun.Graph.Client.answer
#print axioms URMBitRun.Graph.Client.split
