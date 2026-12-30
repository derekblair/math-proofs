import URMPostorderOrdinary
import URMPostorderBagSearch

/-!
An unconditional grouping theorem at ordinary treewidth. The minimum
below is for analysis only. The executable grouping takes a projection
from records to endpoint pairs and the record list.
-/
namespace URMSeparator.Build

variable {E : Type} (f : E → Nat × Nat) (es : List E)

/-- Isolates outside the record support are omitted. Extra names may
occur in the witness but they count towards the bag bound. -/
def Fits (t : Nat) : Prop :=
  ∃ d, Ordinary.Witness (graph f es) (labels f es) (t+1) d

private theorem least (P : Nat → Prop) (n : Nat) (ok : P n) :
    ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ i, i < n ∧ P i
    · obtain ⟨i,h,p⟩ := smaller
      exact ih i h p
    exact ⟨n,ok,fun i p => Nat.le_of_not_gt (fun h => smaller ⟨i,h,p⟩)⟩

theorem attainable : Fits f es ((labels f es).length - 1) := by
  exact ⟨.single (labels f es),by
    change (labels f es).length ≤ (labels f es).length - 1 + 1
    omega,fun _ m => m,fun _ a _ b _ => ⟨a,b⟩⟩

noncomputable def treewidth := Classical.choose (least _ _ (attainable f es))

theorem treewidth_spec :
    Fits f es (treewidth f es) ∧ ∀ i, Fits f es i → treewidth f es ≤ i :=
  Classical.choose_spec (least _ _ (attainable f es))

theorem treewidth_bound : treewidth f es ≤ 2*es.length - 1 :=
  Nat.le_trans ((treewidth_spec f es).2 _ (attainable f es))
    (Nat.sub_le_sub_right (labels_bound f es) _)

/-- The successful guess can be smaller than t+1. The actual output
bags are a certificate at width 4 times that guess. -/
theorem bags :
    let a := search (graph f es) (labels f es)
    let t := treewidth f es
    a.1 ≤ (t+1)*((labels f es).length * 3^(3*(t+1)+1)) ∧
      1 ≤ a.2.1 ∧ a.2.1 ≤ t+1 ∧
      Ordinary.Witness (graph f es) (labels f es) (4*a.2.1+1) a.2.2.ordinary := by
  obtain ⟨_,w⟩ := (treewidth_spec f es).1
  obtain ⟨count,lo,hi,h⟩ := bound (Shape.distinct_nodup _) w.binary
  exact ⟨count,lo,hi,h.tree.ordinary⟩

/-- Trials include failed guesses. No assumption of distinct labels
across records, simplicity, nonempty input or a supplied width. -/
theorem grouping :
    let a := group f es
    let t := treewidth f es
    a.1 ≤ (t+1)*(2*es.length * 3^(3*(t+1)+1)) ∧ 1 ≤ a.2.1 ∧ a.2.1 ≤ t+1 ∧
      a.2.2.Trim ∧ a.2.2.rows.Perm es ∧ a.2.2.width f ≤ 4*(t+1) := by
  obtain ⟨_,w⟩ := (treewidth_spec f es).1
  exact group_bound f es w.binary

end URMSeparator.Build

#print axioms URMSeparator.Build.treewidth_spec
#print axioms URMSeparator.Build.treewidth_bound
#print axioms URMSeparator.Build.bags
#print axioms URMSeparator.Build.grouping
