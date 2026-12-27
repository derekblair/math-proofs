import URMTableSpace
import URMTableRewind

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Linker.Producer
variable {b : ℕ}

/-- Scratch state after consuming the specified prefix. The caller
may stop just before a hit or include the successful probe. -/
def saved (u : State b) : List (State b) → Tally (List Bool) → Tally (List Bool)
  | [], a => a
  | v::vs, a =>
    let bits := true::encodeKey v
    let m := min (encodeKey u).length (encodeKey v).length
    saved u vs (saveRecord a bits (equalKey u v).gates (bits.length+4*m)
      (tagChecks (payload v)+2+3*(m+1)))

theorem seek_skip (u : State b) (vs ws : List (State b)) (miss : u ∉ vs)
    (tail : List Bool) (a : Tally (List Bool)) :
    seek b (encodeKey u) (pack (vs ++ ws) ++ tail) a =
      seek b (encodeKey u) (pack ws ++ tail) (saved u vs a) := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    have no : (compareBits (encodeKey u) (encodeKey v)).value ≠ true :=
      fun h => miss (List.mem_cons.mpr (.inl ((equalKey_iff u v).mp h)))
    have enc : (payloadField b).write (payload v) = encodeKey v := rfl
    have rest : u ∉ vs := fun h => miss (List.mem_cons_of_mem _ h)
    simp only [List.cons_append,pack,List.append_assoc,seek,fetch_key,enc,testQuery_eq,
      if_neg no,saved,List.length_cons]
    apply ih
    exact rest

theorem saved_space (u : State b) (vs ws : List (State b)) (a : Tally (List Bool)) :
    (saved u vs a).value.length + (pack ws).length =
      a.value.length + (pack (vs ++ ws)).length := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [saved,ih]
    let m := min (encodeKey u).length (encodeKey v).length
    have h := save_space a (true::encodeKey v) (pack (vs ++ ws))
      (equalKey u v).gates ((true::encodeKey v).length+4*m) (tagChecks (payload v)+2+3*(m+1))
    simpa only [List.cons_append,pack] using h

/-- At any probe boundary charge the pending raw stack, one marked
query, all saved bits and the unread representative stack together.
The query reserve can pay for the new marked key at a stop. -/
theorem active_space (m : ℕ) (t : Tree b) (xs ys : List (State b)) (u : State b)
    (eq : (xs ++ [u]) ++ ys = rawStates m t) (vs ws : List (State b))
    (rows : vs ++ ws = (distinctRows ys).value) :
    (pile xs [false]).1.length + ((encodeKey (labelOf u)).length+1) +
      (saved (labelOf u) vs ⟨[],0,0,0⟩).value.length + (pack ws).length ≤
      2 + attempts b * (1 + keyWidth b) := by
  have bound := boundary_space m t (xs ++ [u]) ys eq
  have made := (gather_eq ys).1
  simp only [gatherTape,drain_pile,drain] at made
  rw [made] at bound
  have splitLen := saved_space (labelOf u) vs ws ⟨[],0,0,0⟩
  rw [rows] at splitLen
  have same : (encodeKey (labelOf u)).length = (encodeKey u).length := by
    simp only [encodeKey,tag_length,List.length_ofFn] <;> rfl
  rw [pile_append] at bound
  simp only [pile,Sequential.emit_spec,List.length_cons,List.length_append] at bound
  simp only [List.length_nil] at splitLen
  omega

/-- The query reserve also covers each split inside a comparison.
The table term still reserves the record currently being fetched. -/
theorem active_query_space (m : ℕ) (t : Tree b) (xs ys : List (State b)) (u : State b)
    (eq : (xs ++ [u]) ++ ys = rawStates m t) (vs ws : List (State b))
    (rows : vs ++ ws = (distinctRows ys).value) (moved rest : List Bool)
    (part : moved ++ rest = encodeKey (labelOf u)) :
    (pile xs [false]).1.length + (moved.reverse.length + rest.length + 1) +
      (saved (labelOf u) vs ⟨[],0,0,0⟩).value.length + (pack ws).length ≤
      2 + attempts b * (1 + keyWidth b) := by
  have len : moved.reverse.length + rest.length = (encodeKey (labelOf u)).length := by
    rw [List.length_reverse,← List.length_append,part]
  rw [len]
  exact active_space m t xs ys u eq vs ws rows

/-- In a child pass, after moving vs, the destination holds the
reversed prefix above one fresh stop. Both stops are live until
the source stop is consumed. The two suffixes may be unrelated. -/
theorem turn_space (vs ws : List (State b)) (src dst : List Bool) :
    (pack vs.reverse ++ dst).length + (pack ws ++ src).length =
      (pack (vs ++ ws) ++ src).length + dst.length + 1 := by
  have splitLen := pack_split vs ws
  simp only [List.length_append,(reverse_prices vs).1]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.seek_skip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.saved_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.active_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.active_query_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.turn_space
