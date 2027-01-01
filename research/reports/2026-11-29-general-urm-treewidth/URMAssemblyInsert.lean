import URMAssemblyExpand

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMChoice

structure Batch (K V : Type) (n m : ℕ) where
  book : Book V n m
  rows : Table K V m
  tests : ℕ

variable {K V : Type} [DecidableEq K] {n m : ℕ} {s : Book V n m}
    {xs : Table K V m} {ys : Blocks K V m}

/-- At the first equal key write one competition. Until then only
the key list is traversed. On a miss the new reference is already
available and no instruction is written. -/
def putRef (s : Book V n m) (k : K) (x : Source V m) : Table K V m → Batch K V n m
  | [] => ⟨s,[(k,x)],0⟩
  | (j,y)::tail =>
    if k = j then
      let op := Op.alt (link n s.length x) (link n s.length y)
      ⟨s.write op,(j,.reg s.length)::tail,1⟩
    else
      let a := putRef s k x tail
      ⟨a.book,(j,y)::a.rows,a.tests+1⟩

theorem putRef_spec (k : K) {x : Source V m} {z : Term V m}
    (h : Holds s x z) (g : Pairs (Holds s) xs ys) :
    Keeps s (putRef s k x xs).book ∧
    (putRef s k x xs).book.length ≤ s.length+1 ∧
    Pairs (Holds (putRef s k x xs).book) (putRef s k x xs).rows (place k z ys) := by
  induction g with
  | nil => exact ⟨Keeps.refl s,Nat.le_succ _,.cons k h .nil⟩
  | @cons j y w us vs hit tail ih =>
    by_cases eq : k = j
    · rw [putRef,if_pos eq,place,if_pos eq]
      have keep := write_keeps s (.alt (link n s.length x) (link n s.length y))
      exact ⟨keep,le_rfl,.cons j (write_alt h hit) (keep_table keep tail)⟩
    · rw [putRef,if_neg eq,place,if_neg eq]
      exact ⟨ih.1,ih.2.1,.cons j (ih.1 hit) ih.2.2⟩

theorem putRef_tests (k : K) (x : Source V m) (g : Pairs (Holds s) xs ys)
    {rs : Rows K (Word m)} (a : Aligned ys rs) :
    (putRef s k x xs).tests = probes k rs := by
  induction g generalizing rs with
  | nil => cases rs <;> simp_all [Aligned,putRef,probes]
  | cons j hit tail ih =>
    cases rs with
    | nil => simp [Aligned] at a
    | cons p ps =>
      obtain ⟨i,v⟩ := p
      simp only [Aligned,List.map_cons,List.cons.injEq] at a
      obtain ⟨eq,rest⟩ := a
      subst i
      by_cases e : k = j <;> simp [putRef,probes,e,ih rest]

def rootRef (k : K) : Table K V m → Source V m
  | [] => .off
  | (j,x)::tail => if j = k then x else rootRef k tail

theorem rootRef_spec (k : K) (g : Pairs (Holds s) xs ys) :
    Holds s (rootRef k xs) (fetch k ys) := by
  induction g with
  | nil => exact ⟨trivial,fun _ => rfl⟩
  | cons j hit _ ih =>
    by_cases eq : j = k
    · rw [rootRef,if_pos eq,fetch,if_pos eq]
      exact hit
    · rw [rootRef,if_neg eq,fetch,if_neg eq]
      exact ih

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.putRef_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.putRef_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.rootRef_spec
