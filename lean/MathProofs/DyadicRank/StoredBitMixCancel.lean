import MathProofs.DyadicRank.StoredBitMixWeights
import Mathlib.Logic.Function.Basic

/-! A compatible word permits the prescribed middle images. Summing
its children multiplies its contribution by one minus the number of
earlier occurrences of the next image. This gives cancellation over
any commutative ring, including small characteristics. -/
namespace DyadicRank.StoredBit.Mix
open scoped Classical

def Compatible (w ys : List ℕ) := ∃ f : ℕ → ℕ, w.map f = ys

theorem old_iff {w : List ℕ} {i : ℕ} (hi : i ∈ w) (f : ℕ → ℕ) (x : ℕ) :
    Compatible (i :: w) (x :: w.map f) ↔ f i = x := by
  constructor
  · rintro ⟨g, hg⟩
    rw [List.map_cons, List.cons.injEq] at hg
    exact (List.map_inj_left.mp hg.2 _ hi).symm.trans hg.1
  · intro h
    exact ⟨f, by rw [List.map_cons, h]⟩

theorem new_ok (w : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    Compatible (opened w :: w) (x :: w.map f) := by
  refine ⟨Function.update f (opened w) x, ?_⟩
  rw [List.map_cons, Function.update_self]
  exact congrArg (List.cons x) (List.map_congr_left fun _ hi =>
    Function.update_of_ne (ne_of_lt (below_opened hi)) _ _)

variable (K : Type) [CommRing K]

noncomputable def mass (ys w : List ℕ) : K :=
  if Compatible w ys then mu K w else 0

theorem count_sum (w : List ℕ) (g : ℕ → K) :
    ((List.range (opened w)).map (fun i => (w.count i : K) * g i)).sum = (w.map g).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_range.mpr (below_opened (List.mem_toFinset.mp hi)))
  · intro i _ hi
    rw [List.count_eq_zero.mpr (fun h => hi (List.mem_toFinset.mpr h)), Nat.cast_zero, zero_mul]

theorem old_sum {w : List ℕ} (hw : restricted w) (f : ℕ → ℕ) (x : ℕ) :
    ((List.range (opened w)).map (fun i => mass K (x :: w.map f) (i :: w))).sum =
      ((w.map f).count x : K) * (-mu K w) := by
  let g : ℕ → K := fun z => if z = x then -mu K w else 0
  have h : ((w.map f).map g).sum = ((w.map f).count x : K) * (-mu K w) := by
    rw [List.sum_map_eq_nsmul_single x g (fun z hz _ => by simp [g, hz]), nsmul_eq_mul]
    simp [g]
  rw [← h, List.map_map, ← count_sum]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  rw [mass, old_iff (opened_mem hw hi'), mu, ite_eq_right (ne_of_lt hi')]
  by_cases he : f i = x <;> simp [g, he]

theorem children_sum {w : List ℕ} (hw : restricted w) (ys : List ℕ) (x : ℕ) :
    ((children w).map (mass K (x :: ys))).sum =
      (1 - (ys.count x : K)) * mass K ys w := by
  by_cases hc : Compatible w ys
  · obtain ⟨f, rfl⟩ := hc
    rw [children, List.map_map, List.sum_range_succ]
    change ((List.range (opened w)).map (fun i => mass K (x :: w.map f) (i :: w))).sum +
      mass K (x :: w.map f) (opened w :: w) = _
    rw [old_sum K hw, mass, ite_eq_left (new_ok _ _ _), mu, ite_eq_left rfl, mass,
      ite_eq_left (show Compatible w (w.map f) from ⟨f, rfl⟩)]
    ring
  · have hz : ∀ v ∈ children w, mass K (x :: ys) v = 0 := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      rw [mass, ite_eq_right]
      rintro ⟨f, hf⟩
      exact hc ⟨f, (List.cons.inj hf).2⟩
    rw [show mass K ys w = 0 from ite_eq_right hc, mul_zero]
    refine List.sum_eq_zero fun z hz' => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz'
    exact hz v hv

theorem generation_sum (ws : List (List ℕ)) (hw : ∀ w ∈ ws, restricted w)
    (ys : List ℕ) (x : ℕ) :
    ((ws.flatMap children).map (mass K (x :: ys))).sum =
      (1 - (ys.count x : K)) * (ws.map (mass K ys)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, children_sum K (hw w List.mem_cons_self),
      ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)), List.map_cons, List.sum_cons, mul_add]

theorem cancel (ys : List ℕ) :
    ((partitions ys.length).map (mass K ys)).sum = if ys.Nodup then 1 else 0 := by
  induction ys with
  | nil =>
    have h : Compatible [] [] := ⟨id, rfl⟩
    simp [partitions, mass, h, mu]
  | cons x ys ih =>
    rw [List.length_cons, partitions,
      generation_sum K _ (fun w hw => ((mem_partitions _ _).mp hw).2), ih]
    by_cases hn : ys.Nodup
    · by_cases hx : x ∈ ys
      · simp [hn, hx, hn.count_eq_one_of_mem hx]
      · simp [hn, hx, List.count_eq_zero.mpr hx]
    · simp [hn]

end DyadicRank.StoredBit.Mix
