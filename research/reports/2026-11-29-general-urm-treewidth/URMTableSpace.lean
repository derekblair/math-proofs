import URMTableCollection
import URMLinkGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Linker.Producer Sequential
variable {b : ℕ}

/-- A hit needs no additional cells in the resulting table. A miss
adds exactly one marked record, including when the table was empty. -/
theorem remember_size (u : State b) (xs : List (State b)) :
    (pack (remember u xs).value).length ≤ (pack xs).length + ((encodeKey u).length+1) := by
  induction xs with
  | nil =>
    simp only [remember,pack,List.length_cons,List.length_append]
    omega
  | cons v vs ih =>
    by_cases h : (equalKey u v).value = true
    · simp only [remember,if_pos h]
      exact Nat.le_add_right _ _
    · simp only [remember,if_neg h,pack,List.length_cons,List.length_append]
      omega

theorem distinct_size (xs : List (State b)) :
    (pack (distinctRows xs).value).length ≤ (pack xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons u us ih =>
    have same : (encodeKey (labelOf u)).length = (encodeKey u).length := by
      simp only [encodeKey,tag_length,List.length_ofFn] <;> rfl
    have step := remember_size (labelOf u) (distinctRows us).value
    rw [same] at step
    simp only [distinctRows,representative_spec,pack,List.length_cons,List.length_append]
    omega

theorem pile_append (xs ys : List (State b)) (s : List Bool) :
    (pile (xs ++ ys) s).1 = (pile ys (pile xs s).1).1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append,pile,ih]

theorem pile_length (xs : List (State b)) (s : List Bool) :
    (pile xs s).1.length + 1 = (pack xs).length + s.length := by
  induction xs generalizing s with
  | nil => simp [pile,pack,add_comm]
  | cons u us ih =>
    simp only [pile,emit_spec,ih,pack,List.length_append,List.length_cons]
    omega

theorem pack_split (xs ys : List (State b)) :
    (pack xs).length + (pack ys).length = (pack (xs ++ ys)).length + 1 := by
  induction xs with
  | nil => simp [pack,add_comm]
  | cons u us ih =>
    simp only [List.cons_append,pack,List.length_cons,List.length_append]
    omega

/-- A unary count followed by all bodies has the same length as
one marker per body followed by a stop. -/
theorem pack_series (xs : List (State b)) :
    (pack xs).length = ((series (payloadField b)).write (xs.map payload)).length := by
  simp only [series,tag_length,List.length_map]
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have enc : (payloadField b).write (payload u) = encodeKey u := rfl
    simp only [pack,List.map_cons,List.flatMap_cons,enc,List.length_cons,List.length_append]
    omega

/-- After popping the suffix, exactly the prefix remains on the
raw stack. This identity includes the costs accrued so far by drain. -/
theorem drain_split (xs ys : List (State b)) (a : Tally (List Bool)) :
    drain b (pile (xs ++ ys) [false]).1 a =
      drain b (pile xs [false]).1 (ys.foldr popRow a) := by
  rw [pile_append,drain_pile ys]

/-- Simultaneous length at every record boundary. This covers the
two logical bit lists, excluding temporary copies within an insertion,
the separate linker description and any storage for recursion. -/
theorem boundary_space (m : ℕ) (t : Tree b) (xs ys : List (State b))
    (eq : xs ++ ys = rawStates m t) :
    (pile xs [false]).1.length + (ys.foldr popRow ⟨[false],0,2,0⟩).value.length ≤
      2 + attempts b * (1 + keyWidth b) := by
  have made := (gather_eq ys).1
  simp only [gatherTape,drain_pile,drain_stop,stopDrain] at made
  rw [made]
  have pending := pile_length xs [false]
  have splitLen := pack_split xs ys
  rw [eq,pack_series,raw_payloads] at splitLen
  have cap := raw_bound m t
  have small := distinct_size ys
  simp only [List.length_cons,List.length_nil] at pending
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.remember_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.distinct_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pile_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pile_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pack_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pack_series
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.drain_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.boundary_space
