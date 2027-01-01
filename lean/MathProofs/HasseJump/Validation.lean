import MathProofs.HasseJump.Run

/-! # Checking supplied schedules and cover comparability -/
namespace HasseJump
open HasseTreedepth

variable {V : Type*} [DecidableEq V] (p : V → Option V)

def checkParents : V → List V → Bool
  | x, [] => decide (p x = none)
  | x, y :: a => decide (p x = some y) && checkParents y a

theorem checkParents_iff (x : V) (a : List V) :
    checkParents p x a.reverse = true ↔ Chain p x a := by
  constructor
  · generalize h : a.reverse = l
    rw [← List.reverse_reverse a, h]
    clear h
    induction l generalizing x with
    | nil => simp only [checkParents, decide_eq_true_eq]; exact Chain.root x
    | cons y l ih =>
      simp only [checkParents, Bool.and_eq_true, decide_eq_true_eq, List.reverse_cons]
      exact fun h => Chain.cons y x _ h.1 (ih y h.2)
  · intro h
    induction h with
    | root x hx => simp [checkParents, hx]
    | cons y x a hy _ ih => simp [checkParents, hy, ih]

variable [Fintype V] (S : Schedule V)

def checkSchedule : Bool :=
  decide (S.map Prod.fst).Nodup &&
  decide (∀ q ∈ S, checkParents p q.1 q.2.reverse = true) &&
  decide (∀ x : V, x ∈ S.map Prod.fst) &&
  decide (∀ q ∈ S, ∀ y ∈ q.2, (S.map Prod.fst).idxOf q.1 < (S.map Prod.fst).idxOf y)

theorem checkSchedule_iff : checkSchedule p S = true ↔ IsSched p S := by
  simp only [checkSchedule, Bool.and_eq_true, decide_eq_true_eq, checkParents_iff]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨h.nodup, h.chain⟩, h.total⟩, h.order⟩⟩

def listedAncestor (x y : V) : Bool :=
  decide (y = x ∨ ∃ q ∈ S, q.1 = x ∧ y ∈ q.2)

omit [Fintype V] in
theorem listedAncestor_iff (hs : IsSched p S) (x y : V) :
    listedAncestor S x y = true ↔ Anc p x y := by
  rw [listedAncestor, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨q, hq, rfl, hy⟩)
    · exact .refl
    have h := hs.chain q hq
    generalize q.1 = v, q.2 = l at h hy ⊢
    induction h with
    | root => contradiction
    | cons b a l hb _ ih =>
      refine Relation.ReflTransGen.head hb ?_
      rcases List.mem_append.mp hy with h | h
      · exact ih h
      · rw [List.mem_singleton.mp h]
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hs.total x)
    exact (chain_of_anc (hs.chain q hq) h).imp_right fun hy => ⟨q, hq, rfl, hy⟩

def validate (cov : V → V → Bool) : Bool :=
  checkSchedule p S && decide (∀ x y, cov x y = true →
    listedAncestor S x y = true ∨ listedAncestor S y x = true)

theorem validate_iff (cov : V → V → Bool) :
    validate p S cov = true ↔ IsSched p S ∧
      ∀ x y, cov x y = true → Anc p x y ∨ Anc p y x := by
  rw [validate, Bool.and_eq_true, checkSchedule_iff, decide_eq_true_eq]
  exact and_congr_right fun h => by simp only [listedAncestor_iff p S h]

/-- Return no value for an invalid certificate. -/
def checkedRun (lt : V → V → Prop) [DecidableRel lt] (v : V) : Option ℕ :=
  if validate p S (coversB lt) then some (run allStates (coversB lt) v S) else none

theorem checkedRun_eq (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt] (v : V) :
    checkedRun p S lt v = some (maxBumps (R := lt) Finset.univ) ↔
      IsSched p S ∧ ∀ x y, coversB lt x y = true → Anc p x y ∨ Anc p y x := by
  rw [← validate_iff, checkedRun]
  split
  · next h =>
      obtain ⟨hs, hc⟩ := (validate_iff p S _).mp h
      simp [run_eq_maxBumps hc hs v, h]
  · next h => simp [h]

end HasseJump
