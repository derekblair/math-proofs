import Haar319ConcreteLower
import Haar319Witness

namespace Haar319Matrix

/-- Each state before a move, including the origin and omitting the final state. -/
def beforeMoves {S : Type} (step : S → Fin 3 → S) : S → List (Fin 3) → List S
  | _, [] => []
  | s, c :: w => s :: beforeMoves step (step s c) w

theorem encode_beforeMoves (s : Bool × genGroup) (w : List (Fin 3)) :
    (beforeMoves groupStep s w).map rowEncoding =
      beforeMoves certStep (rowEncoding s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih =>
    simp only [beforeMoves, List.map_cons, ih, encoding_step]

def compactKey (s : Bool × Haar319Row.Row) : Nat :=
  s.2.foldl (fun k x => 256*k+x) (if s.1 then 1 else 0)

def closedStart : Bool × Haar319Row.Row := (true, Array.replicate 7 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem firstRowKeys :
    ((beforeMoves certStep closedStart Haar319.w46).map compactKey).Nodup ∧
    ((beforeMoves certStep closedStart Haar319.w64).map compactKey).Nodup := by
  decide +kernel

theorem nodup_of_nodup_map {S T : Type} (f : S → T) (xs : List S)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map.mpr ⟨a,ha,rfl⟩), ih h.2⟩

theorem concrete_trace_nodup (w : List (Fin 3))
    (h : ((beforeMoves certStep closedStart w).map compactKey).Nodup) :
    (beforeMoves groupStep (true,1) w).Nodup := by
  apply nodup_of_nodup_map rowEncoding
  rw [encode_beforeMoves, encoding_origin]
  exact nodup_of_nodup_map compactKey _ h

theorem concreteVertices46 : (beforeMoves groupStep (true,1) Haar319.w46).Nodup :=
  concrete_trace_nodup _ firstRowKeys.1

theorem concreteVertices64 : (beforeMoves groupStep (true,1) Haar319.w64).Nodup :=
  concrete_trace_nodup _ firstRowKeys.2

#print axioms firstRowKeys
#print axioms concreteVertices46
#print axioms concreteVertices64
end Haar319Matrix
