import URMStreamMarkPeak
import URMStreamMarkVisits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open Linker Linker.Producer TableTape URMTreewidth
open Marks.Head (peak peak_bounds join_space)
variable {b k n w m : ℕ}

/-- Children finish before the two local lists start. The caller
prefix survives each return, so successive fields share the cells. -/
def scriptPeak : Script b w n m → ℕ
  | .leaf us xs => max (us.length+1) (seedHeaders xs)
  | .one c us xs => max (scriptPeak c) (max (us.length+1) (peak seedHeaders xs))
  | .two l r us xs => max (max (scriptPeak l) (scriptPeak r))
      (max (us.length+1) (peak (peak seedHeaders) xs))

theorem unary_peak (xs : List (List (Seed w n m))) :
    peak seedHeaders xs ≤ listPrice seedHeaders xs :=
  (peak_bounds seedHeaders seedHeaders xs (fun _ => le_rfl)).2

theorem binary_peak (xs : List (List (List (Seed w n m)))) :
    peak (peak seedHeaders) xs ≤ listPrice (listPrice seedHeaders) xs :=
  (join_space xs).2

/-- Use a per-node visit bound for space. The total time bound
has to count repeated calls, but the scratch extent does not. -/
theorem peak_bound (n m : ℕ) (o : Outline b k) :
    scriptPeak (description n m o) ≤ 5*2^attemptBits b+1 := by
  have cap (t : Tree b) : localVisits (base m : Word m) t ≤ 2^attemptBits b :=
    (localVisits_le (base m : Word m) t).trans (attempts_power b)
  have raw (t : Tree b) : (rawStates m t).length ≤ 2^attemptBits b :=
    (Raw.emissions_visits m t).trans (cap t)
  have child (t : Tree b) : (keys m t).length ≤ 2^attemptBits b :=
    (Child.stored_visits m t).trans (cap t)
  induction o with
  | leaf =>
    have pos : 0 < (2 : ℕ)^attemptBits b := by positivity
    change max 2 2 ≤ 5*2^attemptBits b+1
    omega
  | add x c ih =>
    have rows := raw (.add x (openTree c))
    have size := child (openTree c)
    simp only [description,scriptPeak,← raw_payloads,List.length_map]
    refine max_le ih (max_le ?_ ?_)
    · omega
    apply le_trans (unary_peak _)
    rw [add_headers]
    omega
  | drop x c ih =>
    have rows := raw (.drop x (openTree c))
    have size := child (openTree c)
    simp only [description,scriptPeak,← raw_payloads,List.length_map]
    refine max_le ih (max_le ?_ ?_)
    · omega
    apply le_trans (unary_peak _)
    rw [drop_headers]
    omega
  | edge x y p c ih =>
    have rows := raw (.edge x y false true 0 (openTree c))
    have size := child (openTree c)
    simp only [description,scriptPeak,← raw_payloads,List.length_map]
    refine max_le ih (max_le ?_ ?_)
    · omega
    apply le_trans (unary_peak _)
    rw [edge_headers]
    omega
  | join l r il ir =>
    have rows := raw (.join (openTree l) (openTree r))
    have size := child (openTree l)
    have pairs := (Child.pairs_visits m (.join (openTree l) (openTree r))).trans
      (cap (.join (openTree l) (openTree r)))
    simp only [Child.pairRows] at pairs
    simp only [description,scriptPeak,← raw_payloads,List.length_map]
    refine max_le (max_le il ir) (max_le ?_ ?_)
    · omega
    apply le_trans (binary_peak _)
    rw [join_headers]
    omega

theorem source_peak {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ) (td : NiceTD V) :
    scriptPeak (Template.source t B td) ≤ 5*2^attemptBits (t+1)+1 := by
  let m := td.introEdges.card
  have h := peak_bound (Nat.log 2 m + 1 + B) m (root t td)
  rw [root,description_eq] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.unary_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.binary_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.peak_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.source_peak
