import URMAssemblyInsert

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMChoice
variable {K V : Type} [DecidableEq K] {n m : ℕ} {s : Book V n m}

/-- The right fold computes a job just before inserting its result.
A competition is emitted immediately, so its new reference is ready
for the next insertion into the same group. -/
def gather (s : Book V n m) : Jobs K V m → Batch K V n m
  | [] => ⟨s,[],0⟩
  | (k,j)::tail =>
    let a := gather s tail
    let b := send a.book j
    let d := putRef b.1 k b.2 a.rows
    ⟨d.book,d.rows,a.tests+d.tests⟩

/-- Each job costs at most two writes before collection. The ordered
comparison list is that of the unrestricted recurrence. -/
theorem gather_spec {xs : Jobs K V m} {ys : Blocks K V m} {rs : Rows K (Word m)}
    (g : Pairs (Ready s 2) xs ys) (a : Aligned ys rs) :
    Keeps s (gather s xs).book ∧
    (gather s xs).book.length ≤ s.length + ys.length*3 ∧
    Pairs (Holds (gather s xs).book) (gather s xs).rows (groupRows ys) ∧
    (gather s xs).tests = comparisons rs := by
  induction g generalizing rs with
  | nil =>
    cases rs with
    | nil => exact ⟨Keeps.refl s,le_rfl,.nil,rfl⟩
    | cons => simp [Aligned] at a
  | @cons k j z us vs ready _ ih =>
    cases rs with
    | nil => simp [Aligned] at a
    | cons p ps =>
      obtain ⟨i,v⟩ := p
      simp only [Aligned,List.map_cons,List.cons.injEq] at a
      obtain ⟨eq,rest⟩ := a
      subst i
      obtain ⟨keep,len,table,tests⟩ := ih rest
      obtain ⟨more,cost,hit⟩ := ready _ keep
      have old := keep_table more table
      obtain ⟨last,bound,rows⟩ := putRef_spec k hit old
      have same := putRef_tests k (send (gather s us).book j).2 old
        (aligned_group (xs := vs) (ys := ps) rest)
      refine ⟨keep.trans (more.trans last),?_,rows,congrArg₂ Nat.add tests same⟩
      rw [List.length_cons,add_mul,one_mul]
      exact bound.trans ((Nat.succ_le_succ (cost.trans (Nat.add_le_add_right len 2))).trans
        (by omega))

/-- Add earlier comparison counts without rescanning any child list. -/
def finishNode (s : Book V n m) (earlier : ℕ) (xs : Jobs K V m) : Batch K V n m :=
  let a := gather s xs
  ⟨a.book,a.rows,earlier+a.tests⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.gather_spec
