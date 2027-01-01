import URMKruskal

namespace URMForestLift
variable {V E W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (p : E → V × V)

/-- Exhaustive cut test on a finite interface. -/
def linked (s : E → Bool) (x y : V) : Bool :=
  decide (∀ c : V → Bool, (∀ e, s e = true → c (p e).1 = c (p e).2) → c x = c y)

omit [DecidableEq E] in
theorem linked_iff (s : E → Bool) (x y : V) :
    linked p s x y = true ↔ Path p (fun e => s e) x y := by
  classical
  rw [linked,decide_eq_true_eq]
  constructor
  · intro h
    let c := fun z => decide (Path p (fun e => s e) x z)
    have e : c x = c y := h c (by
      intro i hi
      apply Bool.eq_iff_iff.mpr
      simp only [c,decide_eq_true_eq]
      have d := direct (p := p) (s := fun e => s e) i hi
      exact ⟨fun a => a.trans d, fun a => a.trans (reversePath d)⟩)
    exact of_decide_eq_true (e ▸ (show c x = true from decide_eq_true Relation.ReflTransGen.refl) :
      c y = true)
  · intro path c hc
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
      · exact ih.trans (hc i hi)
      · exact ih.trans (hc i hi).symm

def run (s : E → Bool) : List E → E → Bool
  | [] => s
  | i :: l => run (if linked p s (p i).1 (p i).2 then s else fun e => s e || decide (e = i)) l

theorem run_eq (s : E → Bool) (l : List E) :
    (fun e => run p s l e = true) = scan p (fun e => s e) l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [run,scan,ih]
    congr 1
    by_cases h : linked p s (p i).1 (p i).2 = true
    · simp [h,(linked_iff ..).mp h]
    · simp [h,mt (linked_iff ..).mpr h]

variable [LinearOrder W] (w : E → W)

def forest (l : List E) : E → Bool :=
  run p (fun _ => false) (l.mergeSort fun i j => decide (w j ≤ w i))

theorem forest_greedy (l : List E) (allEdges : ∀ i, i ∈ l) :
    Greedy p w (fun e => forest p w l e) := by
  unfold forest
  rw [run_eq]
  simp only [Bool.false_eq_true]
  apply kruskal
  · simpa using allEdges
  · exact (List.pairwise_mergeSort (le := fun i j => decide (w j ≤ w i))
      (by intro a b c; simp; exact fun h k => k.trans h)
      (by intro a b; simp; exact le_total _ _) l).imp (fun h => of_decide_eq_true h)

end URMForestLift
#print axioms URMForestLift.linked_iff
#print axioms URMForestLift.run_eq
#print axioms URMForestLift.forest_greedy
