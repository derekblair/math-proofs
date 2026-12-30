import MathProofs.HasseJump.ExpressionCoreDisplacement

/-! # Combining the window test and component reduction

Apply the window search to each component and to its quotient. A result
through three colours is certified immediately. Every remaining instance
has no three-colour presentation close to the reference order.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open Profiles (width quotient)
open Exterior (Fast Tapes)
open LocalSupports (PresentsAt adaptive)

variable (d : Bool) (e : ℕ) (X : Poset → List ℕ) (p : Poset)

def refineTest (a : Bool × Source) (s : Source) :=
  (a.1 || decide (s.1 ≤ 3),bif a.1 then a.2 else s)

def refined := refineTest (screen d e p) (search d e X p)

theorem refined_sound : Sound d (refined d e X) := by
  intro q hit
  rw [refined,refineTest] at hit ⊢
  cases h : (screen d e q).1 with
  | true => exact screen_sound d e q h
  | false =>
    simp only [h,Bool.false_or,decide_eq_true_eq] at hit
    obtain ⟨lo,bound,pres⟩ := search_spec d e X q
    have upper := bound.trans (LocalSupports.adaptive_spec d e q).2.1
    have eq : (search d e X q).1 = width d q := by
      by_cases small : width d q ≤ 2
      · exact le_antisymm (upper.trans_eq (Probe.Table.improved_exact d q (.inl small))) lo
      omega
    exact eq ▸ pres

theorem refined_time {M : CostModel} (gen : Fast M d (fun _ => True) X) :
    Fast M d (fun _ => True) (refined d e X) := by
  have finish : PTS M fun q : (Bool × Source) × Source => refineTest q.1 q.2 :=
    (PTS.fst.fst'.or' (PTS.le' PTS.snd.fst' (PTS.const 3))).pair
      (PTS.cond' PTS.fst.fst' PTS.fst.snd' PTS.snd)
  exact ((screen_fast d e M).pair (search_time d e X gen)).post finish

theorem unresolved (h : Reduced (refined d e X) p) :
    Reduced (screen d e) p ∧ 3 < (search d e X p).1 ∧ ¬ Around d e X p 3 := by
  obtain ⟨con,sz,bits⟩ := h
  simp only [refined,refineTest,Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le] at bits
  exact ⟨⟨con,sz,bits.1⟩,bits.2,fun a => bits.2.not_ge (search_le d e X p a)⟩

/-- The generator in the right-hand problem is free to differ from X. -/
theorem unrestricted_iff {M : CostModel} (gen : Fast M d (fun _ => True) X) :
    Tapes M d (fun _ => True) id ↔ ApproxOrders d e M (Reduced (refined d e X)) :=
  (reduction (refined_sound d e X) (refined_time d e X gen)).trans
    (displacement_iff d e M _)

def natural (q : Poset) := List.range q.code.N

theorem natural_time (M : CostModel) : Fast M d (fun _ => True) natural :=
  (Exterior.fast_input M d (fun _ => True)).post (PTS.range' (pts_posetCode.comp pts_N))

theorem natural_iff (M : CostModel) :
    Tapes M d (fun _ => True) id ↔ ApproxOrders d e M (Reduced (refined d e natural)) :=
  unrestricted_iff d e natural (natural_time d M)

def pieces := assemble (restore (refined d e X) (search d e X)) p

theorem pieces_time {M : CostModel} (gen : Fast M d (fun _ => True) X) :
    Fast M d (fun _ => True) (pieces d e X) :=
  assemble_fast (restore_fast (refined_time d e X gen)
    (restrict_fast (search_time d e X gen) (fun _ _ => trivial)))

/-- Only doubly uncertified indices have to meet the global target.
An expensive part is irrelevant when its own result already fits. -/
def LocalFit :=
  ∀ i < p.code.N, let q := Parts.part p i
    (refined d e X q).1 = false → (refined d e X (quotient q)).1 = false →
      (search d e X (quotient q)).1 ≤ width d p

theorem pieces_spec (h : LocalFit d e X p) :
    PresentsAt d p (pieces d e X p) (width d p) := by
  apply assemble_spec
  intro i hi
  apply restore_fits (refined_sound d e X) _ (Parts.width_part p i d)
  intro u v
  exact ⟨_,h i hi u v,(search_spec d e X _).2.2⟩

theorem local_sufficient
    (h : ∀ i < p.code.N, let q := Parts.part p i
      (refined d e X q).1 = false → (refined d e X (quotient q)).1 = false →
      (Probe.Table.improved d (quotient q)).1 ≤ width d p ∨
        ∃ j ≤ width d p, Around d e X (quotient q) j) :
    LocalFit d e X p := by
  intro i hi q u v
  rcases h i hi u v with cheap | ⟨j,le,close⟩
  · exact (search_spec d e X (quotient q)).2.1.trans
      ((LocalSupports.adaptive_spec d e (quotient q)).2.1.trans cheap)
  · exact (search_le d e X (quotient q) close).trans le

end HasseJump.Clique.Search.Cores
