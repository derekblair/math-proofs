import MathProofs.DyadicRank.StoredDagKeys

/-! Postorder code for a formula above an existing table of computed
values. Each duplicate costs zero instructions. This counts generated
code, independently of the time needed to discover equality. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Tape
open scoped Classical
variable {I : Type}

def once (U s : Finset (Formula I)) (a : Formula I) (g : Gate (Space U)) : Code (Space U) :=
  if a ∈ s then [] else [(cell U a,g)]

def binary (m : Bool) {J : Type} (a b : J) : Gate J :=
  if m then .mul a b else .add a b

def emit (U : Finset (Formula I)) : Formula I → Finset (Formula I) → Code (Space U)
  | .leaf _, _ => []
  | .lit z, s => once U s (.lit z) (.const z)
  | .node m a b, s =>
    emit U a s ++ (emit U b (s ∪ keys a) ++
      once U (s ∪ keys a ∪ keys b) (.node m a b) (binary m (source U a) (source U b)))

theorem once_length (U s : Finset (Formula I)) (a : Formula I) (g : Gate (Space U)) :
    (once U s a g).length + s.card = (insert a s).card := by
  by_cases h : a ∈ s
  · simp [once,h,insert_eq_of_mem h]
  · simp [once,h,card_insert_of_notMem h,add_comm]

theorem after_node (s : Finset (Formula I)) (m : Bool) (a b : Formula I) :
    s ∪ keys (.node m a b) = insert (.node m a b) (s ∪ keys a ∪ keys b) := by
  ext t
  simp only [keys,mem_union,mem_insert]
  tauto

theorem after_lit (s : Finset (Formula I)) (z : ℤ) :
    s ∪ keys (.lit z) = insert (.lit z) s := by
  ext t
  simp [keys,or_comm]

theorem length (U : Finset (Formula I)) (a : Formula I) (s : Finset (Formula I)) :
    (emit U a s).length + s.card = (s ∪ keys a).card := by
  induction a generalizing s with
  | leaf i => simp [emit,keys]
  | lit z => rw [emit,after_lit,once_length]
  | node m a b ia ib =>
    rw [emit,List.length_append,List.length_append,after_node,← once_length U _
      (.node m a b) (binary m (source U a) (source U b))]
    have ha := ia s
    have hb := ib (s ∪ keys a)
    omega

end DyadicRank.StoredDag
