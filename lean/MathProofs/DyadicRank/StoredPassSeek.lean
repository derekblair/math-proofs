import MathProofs.DyadicRank.StoredPassSample

/-! The pivot search halts at its first nonzero cell, or after
exactly a unsuccessful probes. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code

def search : List ℕ → Code (Option ℕ)
  | [] => done none
  | i :: is => read (sampleCell i) fun z => if z = 0 then search is else done (some i)

variable {a w i : ℕ} {h : Store} {v : Array ℕ}

theorem skipped (xs ys : List ℕ) (hz : ∀ x ∈ xs, h (sampleCell x) = 0)
    {k : Option ℕ} {t : List Action} (hy : Steps w (search ys) h k h t) :
    Steps w (search (xs ++ ys)) h k h ((xs.map fun j => rd (sampleCell j)) ++ t) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rw [List.cons_append,search,List.map_cons,List.cons_append]
    refine .get ?_
    rw [ite_eq_left (hz x List.mem_cons_self)]
    exact ih (fun _ h => hz _ (List.mem_cons_of_mem _ h))

theorem no_pivot (hv : Vector a h (cell v))
    (hf : (List.range a).find? (fun i => cell v i != 0) = none) :
    Steps w (search (List.range a)) h none h (seek a) := by
  have hz : ∀ x ∈ List.range a, h (sampleCell x) = 0 := by
    intro x hx
    rw [hv x (List.mem_range.mp hx)]
    simpa using List.find?_eq_none.mp hf x hx
  simpa only [List.append_nil,seek] using
    skipped (w := w) (k := none) (t := []) _ [] hz .stop

theorem found (hv : Vector a h (cell v))
    (hf : (List.range a).find? (fun i => cell v i != 0) = some i) :
    Steps w (search (List.range a)) h (some i) h (seek (i+1)) := by
  have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
  obtain ⟨hn,xs,ys,he,hz⟩ := List.find?_eq_some_iff_append.mp hf
  have hx : xs.length < a := by
    have := congrArg List.length he
    simp only [List.length_range,List.length_append,List.length_cons] at this
    omega
  have hl : xs.length = i := by
    have h := congrArg (fun l : List ℕ => l[xs.length]?) he
    simpa [hx] using h
  have hr : List.range i = xs := by
    have ht := congrArg (List.take xs.length) he
    rw [List.take_range,min_eq_left hx.le,List.take_left,hl] at ht
    exact ht
  have zero (x) (h₁ : x ∈ xs) : h (sampleCell x) = 0 := by
    rw [← hr] at h₁
    rw [hv x ((List.mem_range.mp h₁).trans hi)]
    simpa using hz x (hr ▸ h₁)
  have nz : h (sampleCell i) ≠ 0 := by rw [hv _ hi]; simpa using hn
  rw [he,seek,List.range_succ,hr,List.map_append,List.map_singleton]
  apply skipped _ _ zero
  rw [search]
  refine .get ?_
  rw [ite_eq_right nz]
  exact .stop

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
