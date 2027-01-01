import MathProofs.DyadicRank.PairAlphabet

/-! Replace abstract enumeration orders by explicit lists. Values over
dual numbers, instruction counts, scratch offsets and literals all matter. -/
namespace DyadicRank.Tape.Formula
open Finset Ram
variable {I V : Type}

/-- The required properties of a change of order in nested sums. -/
structure Reorders (g f : Formula I) : Prop where
  eval : ∀ {R : Type} [CommRing R] (x : I → R), value x g = value x f
  length : g.size = f.size
  offset : g.peak = f.peak
  literals : SimpleFormula f → SimpleFormula g

theorem Reorders.refl (f : Formula I) : Reorders f f := by
  refine ⟨?_,rfl,rfl,id⟩
  intro R _ x
  rfl

theorem Reorders.binary (m : Bool) {a b c d : Formula I}
    (ha : Reorders a c) (hb : Reorders b d) :
    Reorders (node m a b) (node m c d) := by
  constructor
  · intro R _ x
    rw [value,value,ha.eval x,hb.eval x]
  · rw [size,size,ha.length,hb.length]
  · rw [peak,peak,ha.offset,hb.offset]
  · intro h
    exact ⟨ha.literals h.1,hb.literals h.2⟩

theorem collect_peak_iff (f : V → Formula I) (xs : List V) (d : ℕ) :
    (collect f xs).peak ≤ d ↔ ∀ j ∈ xs, (f j).peak + 1 ≤ d := by
  induction xs with
  | nil => simp [collect,peak]
  | cons j js ih =>
    rw [collect,peak,max_le_iff,ih,List.forall_mem_cons,and_comm]

theorem collect_simple_iff (f : V → Formula I) (xs : List V) :
    SimpleFormula (collect f xs) ↔ ∀ j ∈ xs, SimpleFormula (f j) := by
  induction xs with
  | nil => simp [collect,SimpleFormula,Simple]
  | cons j js ih =>
    rw [collect,SimpleFormula,ih,List.forall_mem_cons,and_comm]

theorem reorders_gather [DecidableEq V] (xs : List V) (s : Finset V)
    (hd : xs.Nodup) (he : xs.toFinset = s) (g f : V → Formula I)
    (h : ∀ j, Reorders (g j) (f j)) :
    Reorders (collect g xs) (gather s f) := by
  subst s
  constructor
  · intro R _ x
    rw [value_collect,value_gather,← List.sum_toFinset _ hd]
    exact sum_congr rfl fun j _ => (h j).eval x
  · rw [size_collect,size_gather,← List.sum_toFinset _ hd]
    exact congrArg (1 + ·) (sum_congr rfl fun j _ => congrArg (· + 1) (h j).length)
  · have eq (d : ℕ) : (collect g xs).peak ≤ d ↔ (gather xs.toFinset f).peak ≤ d := by
      simp only [gather,collect_peak_iff,mem_toList,List.mem_toFinset,fun j => (h j).offset]
    exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)
  · intro hs
    apply (collect_simple_iff g xs).mpr
    intro j hj
    exact (h j).literals ((collect_simple_iff f xs.toFinset.toList).mp hs j
      (mem_toList.mpr (List.mem_toFinset.mpr hj)))

end DyadicRank.Tape.Formula
