import MathProofs.C4Input.Bounds

/-! Tightness in the probe model. Scanning only the point rows determines
the answer without any hypothesis on the cost of local computation. -/

noncomputable section
namespace C4Input

open Configuration
open scoped Classical

variable {Q R : Type}

private def scan (qs : List Q) (answer : List R → Bool) : Strategy Q R := fun h =>
  if hi : h.length < qs.length then .inr qs[h.length] else .inl (answer h.reverse)

private theorem scanRun (answer : List R → Bool) (x : Q → R) (seen todo : List Q) :
    Halts (scan (seen ++ todo) answer) x (seen.map x).reverse
      (answer ((seen ++ todo).map x)) todo.length := by
  induction todo generalizing seen with
  | nil =>
    apply Halts.stop
    simp [scan]
  | cons i todo ih =>
    apply Halts.ask (i := i)
    · simp [scan, List.getElem_append_right]
    · simpa using ih (seen ++ [i])

variable (P : Type) [Membership P P] [Fintype P]

def queries : List (Slot P) := Finset.univ.toList.map fun e => (true,e)

private def verdict (rs : List P) : Bool :=
  decide (∃ g : Input P, Cycle g ∧ (queries P).map (read g) = rs)

private theorem determined (g h : Input P)
    (he : (queries P).map (read g) = (queries P).map (read h)) : Cycle g ↔ Cycle h := by
  have hl (e : Edge P) : ln (g e) = ln (h e) := by
    have hi : (true,e) ∈ queries P := by simp [queries]
    exact List.map_inj_left.mp he _ hi
  have ha : Adj g = Adj h := by
    funext x l
    simp only [Adj, hl]
  simp only [Cycle, ha]

/-- A fixed, nonadaptive strategy with exactly m probes and zero error. -/
theorem scanUpper [ProjectivePlane P P] :
    ∃ a : Strategy (Slot P) P, ∀ g : Input P, Halts a (read g) [] (decide (Cycle g)) (edges P) := by
  refine ⟨scan (queries P) (verdict P), fun g => ?_⟩
  have h : verdict P ((queries P).map (read g)) = decide (Cycle g) := by
    apply Bool.eq_iff_iff.mpr
    simp only [verdict, decide_eq_true_eq]
    exact ⟨fun ⟨f,hf,he⟩ => (determined P f g he).mp hf, fun hg => ⟨g,hg,rfl⟩⟩
  have hn : (queries P).length = edges P := by simp [queries, countEdges]
  simpa only [List.nil_append, List.map_nil, List.reverse_nil, h, hn] using
    scanRun (verdict P) (read g) [] (queries P)

end C4Input
