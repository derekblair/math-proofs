import HasseGuidedStream
import HasseViewIndex

/-! Index a submitted packet sequence starting at a live file. Each
accepted tile contributes its band inputs, including the affine line
for a cycle. A later rejection discards the entire index. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}

private def savePackets (P : Program K L) (eq : MatchPC L) :
    List Packet → State K L Tally → List (TileView K L) →
      Option (State K L Tally × List (TileView K L))
  | [], s, acc => some (s,acc.reverse)
  | _ :: _, ⟨none,_,_⟩, _ => none
  | (g,t) :: xs, ⟨some l,v,a⟩, acc =>
    match readTile P eq l v t g with
    | none => none
    | some r => savePackets P eq xs (deposit a (r.1,r.2,t)) (viewTile P eq l v t g :: acc)

def indexPackets (P : Program K L) (eq : MatchPC L) (s : State K L Tally) (xs : List Packet) :=
  savePackets P eq xs s []

def lookupPackets (P : Program K L) (eq : MatchPC L) (s : State K L Tally) (xs : List Packet) :
    ℕ → Option (Shot K L) :=
  match indexPackets P eq s xs with
  | none => fun _ => none
  | some (_,vs) => findShot P vs

private theorem savePackets_eq (P : Program K L) (eq : MatchPC L) (xs : List Packet)
    (s : State K L Tally) (acc : List (TileView K L)) :
    (savePackets P eq xs s acc).map Prod.fst = xs.foldl (acceptPacket P eq) (some s) := by
  have failed (ys : List Packet) : ys.foldl (acceptPacket P eq) none = none := by
    induction ys with
    | nil => rfl
    | cons y ys ih => exact ih
  induction xs generalizing s acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,t⟩ := x
    obtain ⟨pc,v,a⟩ := s
    cases pc with
    | none => exact (failed xs).symm
    | some l =>
      rw [savePackets,List.foldl_cons,acceptPacket]
      cases readTile P eq l v t g with
      | none => exact (failed xs).symm
      | some r => exact ih (deposit a (r.1,r.2,t)) (viewTile P eq l v t g :: acc)

theorem indexPackets_eq (P : Program K L) (eq : MatchPC L) (s : State K L Tally)
    (xs : List Packet) :
    (indexPackets P eq s xs).map Prod.fst = xs.foldl (acceptPacket P eq) (some s) :=
  savePackets_eq P eq xs s []

variable {s u : State K L Tally} {xs : List Packet}

private theorem savePackets_ok (ok : xs.foldl (acceptPacket P eq) (some s) = some u) :
    ∃ vs : List (TileView K L),
      (∀ acc, savePackets P eq xs s acc = some (u,acc.reverse ++ vs)) ∧
      vs.map TileView.tile = xs.map Prod.snd ∧
      Linked P (cfg s.pc (memory s.stacks 0)) (vs.flatMap fun x => x.edges P)
        (cfg u.pc (memory u.stacks 0)) := by
  induction xs generalizing s with
  | nil =>
    change some s = some u at ok
    cases ok
    refine ⟨[],?_,rfl,rfl⟩
    intro acc
    rw [savePackets,List.append_nil]
  | cons x xs ih =>
    obtain ⟨g,t⟩ := x
    rw [List.foldl_cons] at ok
    obtain ⟨_,_,first,_⟩ := packets_ok ok
    obtain ⟨pc,v,a⟩ := s
    cases pc with
    | none => contradiction
    | some l =>
      rw [acceptPacket] at ok first
      cases read : readTile P eq l v t g with
      | none => rw [read] at first; contradiction
      | some r =>
        rw [read,Option.map_some] at ok
        obtain ⟨vs,save,tiles,rest⟩ := ih ok
        obtain ⟨same,front⟩ := viewTile_ok read
        refine ⟨viewTile P eq l v t g :: vs,?_,?_,?_⟩
        · intro acc
          rw [savePackets,read]
          change savePackets P eq xs (deposit a (r.1,r.2,t)) (viewTile P eq l v t g :: acc) = _
          rw [save,List.reverse_cons,List.append_assoc,List.singleton_append]
        · rw [List.map_cons,List.map_cons,same,tiles]
        · rw [List.flatMap_cons]
          exact front.append rest

/-- All supplied boundaries are preserved. The edges of the views
form a contiguous path between the reader's complete configurations. -/
theorem indexPackets_ok (ok : xs.foldl (acceptPacket P eq) (some s) = some u) :
    ∃ vs : List (TileView K L),
      indexPackets P eq s xs = some (u,vs) ∧ vs.map TileView.tile = xs.map Prod.snd ∧
      Linked P (cfg s.pc (memory s.stacks 0)) (vs.flatMap fun x => x.edges P)
        (cfg u.pc (memory u.stacks 0)) := by
  obtain ⟨vs,save,tiles,links⟩ := savePackets_ok ok
  exact ⟨vs,save [],tiles,links⟩

end HasseCounting.Stack.Replay.Batch
