import URMPostorderTrialClock

namespace URMBitRun.Trial

def value : Word → Nat
  | [] => 0
  | b::xs => 2*value xs + b.toNat

/-- A block contains exactly one copy of each consecutive index, in
the order in which the list recurrence (as opposed to the clock) sees it. -/
theorem indices (n : Nat) (high : Word) :
    (block n high).map value = (List.range (2^n)).map (2^n*value high + ·) := by
  induction n generalizing high with
  | zero => simp [block]
  | succ n ih =>
    rw [block,List.map_append,ih,ih,Nat.pow_succ,Nat.mul_two,List.range_add,
      List.map_append,List.map_map]
    simp only [value,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
      Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_two,Nat.add_mul,
      Function.comp_def,Nat.add_assoc]

theorem block_length (n : Nat) (high : Word) : (block n high).length = 2^n := by
  simpa using congrArg List.length (indices n high)

theorem width {n : Nat} {w high : Word} (h : w ∈ block n high) :
    w.length = n + high.length := by
  induction n generalizing high with
  | zero => simp [block] at h; simp [h]
  | succ n ih =>
    rw [block,List.mem_append] at h
    rcases h with h | h <;> have := ih h <;> simp only [List.length_cons] at this <;> omega

theorem visits (d a : Nat) : (rounds a d).length = d * 2^a := by
  induction d with
  | zero => simp [rounds]
  | succ d ih => simp only [rounds,List.length_append,ih,block_length,Nat.succ_mul]

/-- The actual per-event update. Rejected proposals leave the table alone. -/
def update {R A : Type} (emit : Nat → Option R) (put : R → A → A) (w : Word) (acc : A) :=
  match emit (value w) with
  | some row => put row acc
  | none => acc

/-- The equality needs neither commutativity nor idempotence. In particular
positions that produce equal rows still make separate insertions. -/
theorem collect {R A : Type} (a : Nat) (emit : Nat → Option R)
    (put : R → A → A) (acc : A) :
    (block a []).foldr (update emit put) acc =
      ((List.range (2^a)).filterMap emit).foldr put acc := by
  have all : (block a []).map value = List.range (2^a) := by simpa [value] using indices a []
  rw [← all,List.foldr_filterMap,List.foldr_map]
  rfl

/-- A pause after a suffix of the offers has inserted precisely the
corresponding suffix of the raw list, even across gaps. -/
theorem pause {R A : Type} (a : Nat) (emit : Nat → Option R)
    (put : R → A → A) (acc : A) (left right : List Word) (eq : block a [] = left ++ right) :
    ∃ i, right.foldr (update emit put) acc =
      (((List.range (2^a)).filterMap emit).drop i).foldr put acc := by
  have all : (block a []).map value = List.range (2^a) := by simpa [value] using indices a []
  refine ⟨((left.map value).filterMap emit).length,?_⟩
  rw [← all,eq,List.map_append,List.filterMap_append,List.drop_left,
    List.foldr_filterMap,List.foldr_map]
  rfl

end URMBitRun.Trial

#print axioms URMBitRun.Trial.indices
#print axioms URMBitRun.Trial.width
#print axioms URMBitRun.Trial.visits
#print axioms URMBitRun.Trial.update
#print axioms URMBitRun.Trial.collect
#print axioms URMBitRun.Trial.pause
