import MathProofs.HasseJump.ThinGraph
import MathProofs.HasseJump.SixCycleWitness

/-! # Reading a hitting assignment from a jump optimum

The separator marks have increasing ranks. A complete pair of witnesses
puts its row strictly between consecutive marks. A row with no such pair
can choose its own index, even when the grid has no rows.
-/

namespace HasseJump.Thin
open Finset URMTreewidth HasseTreedepth

variable {q m : ℕ} {I : Input q m}

private def retain (p : Fin m → Fin q) : Slot q m → Point q m
  | .inl x => .inl x
  | .inr (c,b) => .inr (c,p c,b)

private def level (f : Fin q → Fin q) : Point q m → ℕ
  | .inl (.inl r) => 4 * (f r).val + 2
  | .inl (.inr j) => 4 * j.val
  | .inr (_,r,b) => 4 * (f r).val + (if b then 3 else 1)

private theorem ranked_retain {f : Fin q → Fin q} {p : Fin m → Fin q}
    (hit : ∀ c, I c (p c) = some (f (p c))) (x y : Slot q m)
    (e : step I (retain p x) (retain p y)) :
    level f (retain p x) < level f (retain p y) := by
  have col (c) : column I c (p c) = f (p c) := by simp [column,hit]
  rcases x with x | ⟨c,b⟩ <;> rcases y with y | ⟨d,a⟩
  · change marked x y at e
    rcases x with r | i <;> rcases y with s | j
    · exact False.elim e
    · exact False.elim e
    · exact False.elim e
    · change i < j at e
      change 4*i.val < 4*j.val
      omega
  · change x = startAt I d (p d) a at e
    subst x
    cases a <;> simp [retain,startAt,level,col]
  · change endAt I c (p c) b = y at e
    subst y
    cases b <;> simp [retain,endAt,level,col]
    omega
  · change c = d ∧ (p c ≠ p d ∨ (b ≠ a ∧ I c (p c) = none)) at e
    obtain ⟨rfl,h⟩ := e
    simp [hit] at h

theorem dag_of_hits (h : Hits I) :
    ∃ U, IsInducedDAG (graph I) U ∧ U.card = quota q m := by
  obtain ⟨f,hf⟩ := h
  choose p hp using hf
  have inv : Function.LeftInverse slot (retain p) := by rintro (x|⟨c,b⟩) <;> rfl
  refine ⟨univ.image (retain p),dag_iff.mpr ⟨level f,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact ranked_retain hp i j
  · rw [card_image_of_injective _ inv.injective,card_univ,card_slot]

/-- Choose the unique occupied interval, with an arbitrary fallback off the marks. -/
theorem read_gaps (a : Fin (q+1) → ℕ) (b : Fin q → ℕ) (inc : StrictMono a) :
    ∃ f : Fin q → Fin q, ∀ r j : Fin q, a j.castSucc < b r → b r < a j.succ → f r = j := by
  have one (r : Fin q) : ∃ i : Fin q, ∀ j : Fin q,
      a j.castSucc < b r → b r < a j.succ → i = j := by
    by_cases h : ∃ i : Fin q, a i.castSucc < b r ∧ b r < a i.succ
    · obtain ⟨i,lo,hi⟩ := h
      refine ⟨i,fun j u v => ?_⟩
      rcases lt_trichotomy i j with ij|ij|ij
      · have bad := inc.monotone (show i.succ ≤ j.castSucc from ij)
        omega
      · exact ij
      · have bad := inc.monotone (show j.succ ≤ i.castSucc from ij)
        omega
    · exact ⟨r,fun j u v => (h ⟨j,u,v⟩).elim⟩
  choose f hf using one
  exact ⟨f,hf⟩

/-- Sets whose two witnesses for this row survived. -/
def demands (U : Finset (Point q m)) (r : Fin q) : Finset (Fin m) :=
  univ.filter fun c => Sum.inr (c,r,false) ∈ U ∧ Sum.inr (c,r,true) ∈ U

/-- Read the first surviving demand, or use the row index when unrestricted.
No topological sorting or choice of ranks is used by this function. -/
def assign (I : Input q m) (U : Finset (Point q m)) (r : Fin q) : Fin q :=
  if h : (demands U r).Nonempty then column I ((demands U r).min' h) r else r

theorem assign_hits {U : Finset (Point q m)} (dag : IsInducedDAG (graph I) U)
    (size : quota q m ≤ U.card) : ∀ c, ∃ r, I c r = some (assign I U r) := by
  obtain ⟨core,pair⟩ := full dag size
  obtain ⟨g,hg⟩ := dag_iff.mp dag
  let a := fun i => g (.inl (.inr i))
  let b := fun r => g (.inl (.inl r))
  have inc : StrictMono a := fun i j h => hg _ (core (.inr i)) _ (core (.inr j)) h
  obtain ⟨f,hf⟩ := read_gaps a b inc
  have forced (r : Fin q) (c : Fin m) (hc : c ∈ demands U r) : f r = column I c r := by
    obtain ⟨lo,hi⟩ := (mem_filter.mp hc).2
    let j := column I c r
    have left : a j.castSucc < b r :=
      (hg _ (core (.inr j.castSucc)) _ lo rfl).trans (hg _ lo _ (core (.inl r)) rfl)
    have right : b r < a j.succ :=
      (hg _ (core (.inl r)) _ hi rfl).trans (hg _ hi _ (core (.inr j.succ)) rfl)
    exact hf r j left right
  intro c
  obtain ⟨r,lo,hi,ok⟩ := pair c
  have hc : c ∈ demands U r := mem_filter.mpr ⟨mem_univ _,lo,hi⟩
  have ne : (demands U r).Nonempty := ⟨c,hc⟩
  have same : assign I U r = column I c r := by
    rw [assign,dite_eq_left ne]
    exact (forced r _ (min'_mem _ ne)).symm.trans (forced r c hc)
  refine ⟨r,?_⟩
  rw [same,column]
  cases e : I c r with
  | none => exact (ok e).elim
  | some k => rfl

theorem hits_of_dag {U : Finset (Point q m)} (dag : IsInducedDAG (graph I) U)
    (size : quota q m ≤ U.card) : Hits I :=
  ⟨assign I U,assign_hits dag size⟩

theorem max_le (I : Input q m) : maxInducedDAG (graph I) ≤ quota q m := by
  obtain ⟨U,h,eq⟩ := exists_inducedDAG_eq_maxInducedDAG (graph I)
  rw [← eq]
  exact dag_bound h

theorem hits_iff_max (I : Input q m) : Hits I ↔ maxInducedDAG (graph I) = quota q m := by
  constructor
  · intro h
    obtain ⟨U,dag,eq⟩ := dag_of_hits h
    exact le_antisymm (max_le I) (eq.ge.trans (card_le_maxInducedDAG dag))
  · intro h
    obtain ⟨U,dag,eq⟩ := exists_inducedDAG_eq_maxInducedDAG (graph I)
    exact hits_of_dag dag (eq.trans h).ge

open SixCycle

-- Resolve equality before substituting the nested sums and products of
-- Point for V. The lift uses this same decision procedure at every vertex.
scoped instance indexDecidableEq {V : Type} [DecidableEq V] (D : Digraph V) :
    DecidableEq (Index D) := inferInstance

theorem hits_iff_bumps (I : Input q m) :
    Hits I ↔ maxBumps (R := rel (graph I)) univ = quota q m + 2 * (graph I).arcs.card := by
  rw [max_bumps,hits_iff_max,Nat.add_right_cancel_iff]

/-- The test adds the quota instead of subtracting it. This also works
when empty rows make the quota larger than the entire source graph. -/
theorem hits_iff_jumps {w : List (Vertex (graph I))}
    (hw : w ∈ minJumpExts (R := rel (graph I)) univ) :
    Hits I ↔ jumps (R := rel (graph I)) w + 1 + quota q m =
      2 * Fintype.card (Point q m) + 2 * (graph I).arcs.card := by
  have le : maxInducedDAG (graph I) ≤ Fintype.card (Point q m) := by
    obtain ⟨U,_,eq⟩ := exists_inducedDAG_eq_maxInducedDAG (graph I)
    rw [← eq]
    exact card_le_univ U
  rw [hits_iff_max,jumps_optimal _ hw,dfvs]
  have pos : 0 < Fintype.card (Point q m) := by rw [card_point]; omega
  omega

theorem hits_iff_kept {w : List (Vertex (graph I))}
    (hw : w ∈ minJumpExts (R := rel (graph I)) univ) :
    Hits I ↔ (kept (graph I) w).card = quota q m := by
  rw [(project_optimal _ hw).2,hits_iff_max]

/-- Checking the decoded word suffices, even without a supplied objective value. -/
theorem hits_iff_assignment {w : List (Vertex (graph I))}
    (hw : w ∈ minJumpExts (R := rel (graph I)) univ) :
    Hits I ↔ ∀ c, ∃ r, I c r = some (assign I (kept (graph I) w) r) := by
  exact ⟨fun h => assign_hits (project_optimal _ hw).1 ((hits_iff_kept hw).mp h).ge,
    fun h => ⟨assign I (kept (graph I) w),h⟩⟩

end HasseJump.Thin
