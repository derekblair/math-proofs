import URMTableCounter
import URMTableProbeFrame

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits
variable {d : ℕ}

abbrev FrameRun := Output (List Bool × ProbeState)

/-- Test carry before inspecting the tape. The last failed step
costs an adder even for a zero-length field. -/
def wordFixed (x : Bus d) (xs : List Bool) (s : ProbeState) : FrameRun :=
  let z := down x
  if z.value.2 then
    match xs with
    | [] => ⟨([],s),z.gates⟩
    | y::ys =>
      let t := wordFixed z.value.1 ys (probeBit s y)
      ⟨t.value,z.gates+t.gates⟩
  else ⟨(xs,s),z.gates⟩
termination_by structural xs

/-- Start at the cost in bits of the two masks and bag ranks.
Each edge adds two endpoints, a flag and a rank. -/
def wordEdges (step : Bus d) : Bus d → List Bool → ProbeState → FrameRun
  | _, [], s => ⟨([],s),0⟩
  | x, false::xs, s => wordFixed x xs (probeBit s false)
  | x, true::xs, s =>
    let z := CounterTape.low x step
    let t := wordEdges step z.value xs (probeBit s true)
    ⟨t.value,z.gates+t.gates⟩

/-- The first tag is compared and saved, but its length is unused. -/
def wordTags (start step : Bus d) : List Bool → ProbeState → FrameRun
  | [], s => ⟨([],s),0⟩
  | false::xs, s => wordEdges step start xs (probeBit s false)
  | true::xs, s => wordTags start step xs (probeBit s true)

theorem wordFixed_eq (xs tail : List Bool) (s : ProbeState) (fit : xs.length < 2^d) :
    wordFixed (digits d xs.length) (xs ++ tail) s =
      ⟨(tail,xs.foldl probeBit s),5*d*(xs.length+1)⟩ := by
  induction xs generalizing s with
  | nil =>
    rw [wordFixed]
    simp [down_zero,down_gates]
  | cons y ys ih =>
    rw [List.length_cons] at fit
    rw [List.length_cons,List.cons_append,wordFixed]
    simp only [down_succ fit,down_gates,if_true,if_pos (rfl : true = true),
      ih (probeBit s y) (by omega),List.foldl_cons]
    congr 1 <;> ring

theorem wordEdges_eq (n step v : ℕ) (xs tail : List Bool) (s : ProbeState)
    (len : n+v*step = xs.length) (fit : xs.length < 2^d) :
    wordEdges (digits d step) (digits d n) (tag v xs ++ tail) s =
      ⟨(tail,(tag v xs).foldl probeBit s),5*d*(v+xs.length+1)⟩ := by
  induction v generalizing n s with
  | zero =>
    simp only [zero_mul,add_zero] at len
    subst n
    simp only [tag,List.cons_append,wordEdges,wordFixed_eq xs tail (probeBit s false) fit,
      List.foldl_cons,zero_add]
  | succ v ih =>
    rw [Nat.succ_mul] at len
    have next : n+step+v*step = xs.length := by omega
    have room : n+step < 2^d := by omega
    simp only [tag,List.cons_append,wordEdges,CounterTape.low_eq,add_digits room,add_gates,
      ih (n+step) (probeBit s true) next,List.foldl_cons]
    congr 1 <;> ring

theorem wordTags_eq (u v n step : ℕ) (xs tail : List Bool) (s : ProbeState)
    (len : n+v*step = xs.length) (fit : xs.length < 2^d) :
    wordTags (digits d n) (digits d step) (tag u (tag v xs) ++ tail) s =
      ⟨(tail,(tag u (tag v xs)).foldl probeBit s),5*d*(v+xs.length+1)⟩ := by
  induction u generalizing s with
  | zero => exact wordEdges_eq n step v xs tail (probeBit s false) len fit
  | succ u ih => exact ih (probeBit s true)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordFixed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordEdges_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordTags_eq
