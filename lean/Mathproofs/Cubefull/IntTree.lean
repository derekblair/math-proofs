import Mathproofs.Cubefull.IntBox

namespace CubefullSearch.IntBox

def Row.neg (r : Row) : Row :=
  ⟨-r.a0, -r.a1, -r.a2, -r.a3, -r.a4, -r.a5, -r.b⟩

theorem neg_eval (r : Row) (x : Fin 6 → ℚ) : r.neg.eval x = -r.eval x := by
  simp only [Row.neg, Row.eval, Int.cast_neg]
  ring

abbrev Rows := List Row
abbrev Witness := List (ℕ × Row)

/-- Reified output of checking closed rational affine regions. The caller
must independently justify each disjunction represented by `choose`. -/
inductive IntTree where
  | leaf (cert : Witness)
  | cut (r : Row) (lo hi : IntTree)
  | choose (alternatives : List (Rows × IntTree))

def holds (path : Rows) (x : Fin 6 → ℚ) : Prop :=
  ∀ r ∈ path, r.eval x ≤ 0

def checkTree : ℕ → IntTree → Rows → Bool
  | 0, _, _ => false
  | _ + 1, .leaf cert, path =>
      check cert && cert.all (fun p => decide (p.2 ∈ path))
  | k + 1, .cut r lo hi, path =>
      checkTree k lo (r :: path) && checkTree k hi (r.neg :: path)
  | k + 1, .choose opts, path =>
      opts.all (fun alt => checkTree k alt.2 (alt.1 ++ path))

/-- The disjunction assumptions needed for one evaluation point. An
omitted alternative is not proved impossible: it must not be the only
one the point satisfies. Fuel exhaustion explicitly rejects. -/
def required : ℕ → IntTree → (Fin 6 → ℚ) → Prop
  | 0, _, _ => False
  | _ + 1, .leaf _, _ => True
  | k + 1, .cut r lo hi, x =>
      if r.eval x ≤ 0 then required k lo x else required k hi x
  | k + 1, .choose opts, x =>
      ∃ alt ∈ opts, holds alt.1 x ∧ required k alt.2 x

theorem tree_sound (k : ℕ) (tree : IntTree) (path : Rows) (x : Fin 6 → ℚ)
    (test : checkTree k tree path = true)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds path x) (hr : required k tree x) : False := by
  induction k generalizing tree path with
  | zero => exact hr
  | succ k ih =>
    cases tree with
    | leaf cert =>
      have ht : (check cert && cert.all (fun p => decide (p.2 ∈ path))) = true := test
      have hc : check cert = true ∧ cert.all (fun p => decide (p.2 ∈ path)) = true := by
        simpa using ht
      apply sound cert hc.1
      refine ⟨x, hx, ?_⟩
      intro p hmem
      have hq : p.2 ∈ path := of_decide_eq_true (List.all_eq_true.mp hc.2 p hmem)
      exact hp p.2 hq
    | cut r lo hi =>
      have ht :
          (checkTree k lo (r :: path) && checkTree k hi (r.neg :: path)) = true := test
      have hc : checkTree k lo (r :: path) = true ∧ checkTree k hi (r.neg :: path) = true := by
        simpa using ht
      by_cases hr0 : r.eval x ≤ 0
      · refine ih lo (r :: path) hc.1 ?_ ?_
        · intro q hq
          rcases List.mem_cons.mp hq with heq | htail
          · simpa [heq] using hr0
          · exact hp q htail
        · simpa only [required, if_pos hr0] using hr
      · refine ih hi (r.neg :: path) hc.2 ?_ ?_
        · intro q hq
          rcases List.mem_cons.mp hq with heq | htail
          · rw [heq, neg_eval]
            exact neg_nonpos.mpr (le_of_not_ge hr0)
          · exact hp q htail
        · simpa only [required, if_neg hr0] using hr
    | choose opts =>
      have ht : opts.all (fun alt => checkTree k alt.2 (alt.1 ++ path)) = true := test
      obtain ⟨alt, hmem, altRows, altNeeds⟩ := hr
      refine ih alt.2 (alt.1 ++ path) (List.all_eq_true.mp ht alt hmem) ?_ altNeeds
      intro q hq
      rcases List.mem_append.mp hq with hleft | hright
      · exact altRows q hleft
      · exact hp q hright

end CubefullSearch.IntBox

#print axioms CubefullSearch.IntBox.tree_sound
