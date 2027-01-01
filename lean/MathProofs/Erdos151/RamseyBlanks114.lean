import MathProofs.Erdos151.RamseyTrace113

/-! Check all possible placements without prescribing the four marked positions.
Select in descending order and stop when four positions have been taken. -/
open Finset
namespace Erdos151.Blanks114
open ActiveCuts.RowMasks Placed112 Trace113

def enough (mask : ℕ) : ℕ → ℕ → Bool
  | 0, d => d == 0
  | k+1, d =>
    if d == 0 then true else enough mask k (if mask.testBit k then d else d-1)

def scan (g : List ℕ) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, b, s, w => s != 4 || decide (limit < w) || enough b g.length 3
  | k+1, b, s, w =>
    if s == 4 then decide (limit < w) || enough b g.length 3
    else scan g limit k b s w &&
      (b.testBit k || scan g limit k ((b ||| 2^k) ||| g.getD k 0) (s+1)
        (w + (support g.length (g.getD k 0)).card))

def test (limit : ℕ) (g : List ℕ) := scan g limit g.length 0 0 0

noncomputable section
open scoped Classical
variable {k d a b s w limit : ℕ} {G : SimpleGraph W} {T M I : Finset W}
  {g : List ℕ} {f : ℕ → W}

theorem count (ok : enough b k d = true) :
    d ≤ ((range k).filter fun i => b.testBit i = false).card := by
  induction k generalizing d with
  | zero => simpa [enough] using ok
  | succ k ih =>
    rw [enough] at ok
    split at ok
    next e => simp [eq_of_beq e]
    have fresh : k ∉ ((range k).filter fun i => b.testBit i = false) := by simp
    rw [range_add_one,filter_insert]
    cases e : b.testBit k
    · simp only [e,Bool.false_eq_true,ite_false] at ok
      have := ih ok
      rw [ite_eq_left rfl,card_insert_of_notMem fresh]
      omega
    · simp only [e,ite_true] at ok
      simpa using ih ok

private theorem finish (r : Layout G T g f) (p : Placement G T M)
    (h : State G T f g.length k a b s M) (ok : enough b g.length 3 = true) : False := by
  let U := (range g.length).filter fun i => b.testBit i = false
  have inj : Set.InjOn f ↑U :=
    fun i u j v => r.inj i (mem_range.mp (mem_filter.mp u).1) j (mem_range.mp (mem_filter.mp v).1)
  have sub : U.image f ⊆ ((T \ M).filter fun x => neighborsIn G M x = ∅) := by
    intro x m
    obtain ⟨i,q,rfl⟩ := mem_image.mp m
    obtain ⟨j,z⟩ := mem_filter.mp q
    have lt := mem_range.mp j
    have no := (h.blocked i lt).not.mp (by simp [z])
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨r.point i lt,fun y => no (.inl y)⟩,?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro y t
    exact no (.inr ⟨y,mem_neighbors.mp t⟩)
  have low : 3 ≤ U.card := count ok
  have := card_le_card sub
  rw [card_image_of_injOn inj,p.blanks] at this
  omega

private theorem reject (r : Layout G T g f) (p : Placement G T M)
    (cap : links G M T ≤ limit) (lt : k ≤ g.length)
    (h : State G T f g.length k a b s I) (sub : I ⊆ M)
    (agree : ∀ i, k ≤ i → i < g.length → f i ∈ M → f i ∈ I)
    (sum : w = links G I T) (ok : scan g limit k b s w = true) : False := by
  induction k generalizing a b s I w with
  | zero =>
    have eq : I = M := Subset.antisymm sub (by
      intro x m
      obtain ⟨i,t,rfl⟩ := r.onto x (p.sub m)
      exact agree i (Nat.zero_le _) t m)
    subst I
    have four := h.size.symm.trans p.four
    exact finish r p h (by simpa [scan,four,sum,not_lt.mpr cap] using ok)
  | succ k ih =>
    rw [scan] at ok
    split at ok
    next four =>
      have eq := eq_of_subset_of_card_le sub (by rw [h.size,p.four,eq_of_beq four])
      subst I
      exact finish r p h (by simpa [sum,not_lt.mpr cap] using ok)
    obtain ⟨skip,take⟩ := Bool.and_eq_true_iff.mp ok
    have t : k < g.length := by omega
    by_cases m : f k ∈ M
    · have free : b.testBit k ≠ true := by
        intro e
        rcases (h.blocked k t).mp e with u|⟨x,u,d⟩
        · exact h.fresh k (by omega) u
        exact p.independent m (sub u) d
      have code : Codes f g.length (g.getD k 0) (neighborsIn G T (f k)) := by
        intro j l
        rw [r.edge k t j l,mem_neighbors]
        exact ⟨fun e => ⟨r.point j l,e⟩,And.right⟩
      have step := h.take r t free
      rw [Subsingleton.elim (show DecidableEq W from fun x y => Classical.propDecidable (x = y)) (inferInstance : DecidableEq W)] at step
      refine ih (by omega) step (insert_subset m sub) ?_ ?_
        ((Bool.or_eq_true_iff.mp take).resolve_left free)
      · intro i l u v
        by_cases eq : i = k
        · rw [eq]
          exact mem_insert_self _ _
        exact mem_insert_of_mem (agree i (by omega) u v)
      rw [size_eq r (show neighborsIn G T (f k) ⊆ T from filter_subset _ _) code,sum,links,links,
        sum_insert (h.fresh k (by omega)),add_comm]
    apply ih (by omega) h.skip sub _ sum skip
    intro i l u v
    have ne : i ≠ k := by rintro rfl; exact m v
    exact agree i (by omega) u v

theorem exclude (r : Layout G T g f) (p : Placement G T M)
    (cap : links G M T ≤ limit) (ok : test limit g = true) : False :=
  reject r p cap le_rfl (initial G T f _) (empty_subset _)
    (by intro i l u; omega) (by simp [links]) ok

end
end Erdos151.Blanks114
