import URMForestPriority

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {E V W : Type} [LinearOrder E] [LinearOrder W]

theorem priority_inj (w : E → W) : Function.Injective (scanKey w) := by
  intro i j h
  exact congrArg (fun x : W ×ₗ OrderDual E => OrderDual.ofDual (ofLex x).2) h

/-- With distinct priorities a rejected occurrence has an earlier
path. Conversely such a path can be lifted to the retained forest
without ever using the occurrence itself. -/
theorem earlier_iff [Fintype E] [LinearOrder V] {p : E → V × V} {w : E → W} {s : E → Prop}
    (g : On p (scanKey w) (fun e => e ∈ (univ : Finset E)) s) (i : E) :
    s i ↔ ¬ Path p (fun j => scanKey w i < scanKey w j) (p i).1 (p i).2 := by
  constructor
  · intro keep path
    apply g.forest i keep
    apply transport id _ path
    intro j lt
    apply transport id _ (g.span j (mem_univ _))
    intro k hk
    refine direct k ⟨hk.1,?_⟩
    intro eq
    subst k
    exact lt.not_ge hk.2
  · intro clear
    by_contra lost
    apply clear
    apply transport id _ (g.span i (mem_univ _))
    intro j hj
    exact direct j (lt_of_le_of_ne hj.2 (fun eq => lost ((priority_inj w eq).symm ▸ hj.1)))

variable [Fintype E] [LinearOrder V] [Fintype V]

/-- The reference sorts the live subtype by occurrence identifier,
then uses descending stable merge sort on the unrefined scores. -/
theorem priority_on (p : E → V × V) (w : E → W) (a : E → Prop) [DecidablePred a] :
    On p (scanKey w) a (fun i => i ∈ accepted p w a) := by
  let l := (univ : Finset (Subtype a)).sort (· ≤ ·)
  let order := l.mergeSort fun i j => decide (w j.val ≤ w i.val)
  have sorted := stable w (fun i : Subtype a => i.val) l
    (pairwise_sort (univ : Finset (Subtype a)) (· ≤ ·))
  have all : ∀ i, i ∈ order := by intro i; simp [order,l]
  have scanOk := kruskal (fun j : Subtype a => p j.val)
    (fun j => scanKey w j.val) order all sorted
  have eq : (fun j : Subtype a => j.val ∈ accepted p w a) =
      (fun j => URMForestLift.run (fun k : Subtype a => p k.val) (fun _ => false) order j = true) := by
    funext j
    simp only [accepted,mem_filter,mem_univ,true_and,masked,dif_pos j.property] <;> rfl
  rw [on_iff (p := p) (w := scanKey w) (accepted_on p w a).sub,eq,run_eq]
  simp only [Bool.false_eq_true]
  exact scanOk

theorem accepted_iff (p : E → V × V) (w : E → W) (i : E) :
    i ∈ accepted p w (fun e => e ∈ (univ : Finset E)) ↔
      ¬ Path p (fun j => scanKey w i < scanKey w j) (p i).1 (p i).2 :=
  earlier_iff (priority_on p w (fun e => e ∈ (univ : Finset E))) i

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.priority_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.earlier_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.priority_on
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.accepted_iff
