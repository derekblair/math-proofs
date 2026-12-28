import URMSpoolBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open KeyBits Linker.Template Linker.Producer
variable {b : ℕ} {α : Type} {p : Codec α}
    {xs us : List (State b)} {ys vs : List α} {f g : Bank → Bank}

/-- Later emissions arrive first. The callback for an earlier
block deposits its bits directly on the later block. -/
theorem chain (a : Acts p xs ys f) (d : Acts p us vs g) :
    Acts p (xs ++ us) (ys ++ vs) (fun z => f (g z)) := by
  intro z
  obtain ⟨i,hi,bi⟩ := d z
  obtain ⟨j,hj,bj⟩ := a (g z)
  refine ⟨i+j,?_,?_⟩
  · rw [hj,hi]
    simp only [painted,flipped,bodies,List.flatMap_append,List.length_append,
      cells_append,ones_add,add_assoc]
  · simp only [budget,bodies,List.flatMap_append,List.length_append] at bi bj ⊢
    omega

theorem tag_tail (i : ℕ) (s : List Bool) : tag i [] ++ s = tag i s := by
  induction i <;> simp_all only [tag,List.cons_append,List.nil_append]

/-- Close one action frame, even if it received no actions.
No raw stop is introduced between adjacent groups. -/
theorem enclose (a : Acts p xs ys f) :
    Acts (series p) xs [ys] (fun z => leave (f (enter z))) := by
  intro z
  obtain ⟨i,hi,bi⟩ := a (enter z)
  refine ⟨i+11+7*ys.length,?_,?_⟩
  · rw [hi]
    simp only [painted,enter,leave,ones_stop,seal_eq,List.length_cons,List.length_nil,
      ones,List.flatMap_cons,List.flatMap_nil,List.append_nil,series,← cells_append,tag_tail]
    congr 1 <;> omega
  · simp only [budget,series,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      tag_length,List.length_cons,List.length_nil] at bi ⊢
    omega

def Handles (p : Codec α) (batch : BranchGroup b (List α)) (step : Bank → Bank) :=
  Acts p batch.states batch.actions step

/-- A callback for the return pass of a child scan. -/
def grouped (step : State b → Bank → Bank) (u : State b) (z : Bank) :=
  leave (step u (enter z))

theorem folded (rows : List (State b)) (spec : State b → BranchGroup b (List α))
    (step : State b → Bank → Bank) (ok : ∀ u, Handles p (spec u) (step u)) :
    Handles (series p) (across rows spec) (fun z => rows.foldr (grouped step) z) := by
  induction rows with
  | nil => exact idle (series p)
  | cons u rows ih =>
    have h := chain (enclose (ok u)) ih
    simp only [Handles,across,List.map_cons,List.flatMap_cons,List.foldr_cons,grouped] at h ⊢
    exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.chain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.tag_tail
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.enclose
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.folded
