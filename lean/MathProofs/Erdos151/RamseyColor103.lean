import MathProofs.Erdos151.RamseyColor102

/-! A list-backed form of the colour-bounded spoke check of
RamseyColor102. There the mask of a position is a function of the
position, `masksOf xs v`, and the kernel of Lean evaluates that function
anew at each syntactically different argument, so a certificate on a
table of several hundred maximal rows recomputes the disjointness masks
thousands of times. Here the masks are a list, `maskList xs xs`, computed
once, and the position selects its entry. The list-backed check equals
the colour-bounded check, so `spokeCheck_of_list` carries a certificate
of either to `spokeCheck`, and `Guard100.copy` consumes it unchanged. -/
namespace Erdos151.ActiveCuts.RowMasks.Color103
open Color102

/-- The disjointness masks of the members of `as` against the list `xs`,
in the order of `as`. -/
def maskList : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | xs, a :: as => disjointMask a xs :: maskList xs as

theorem maskList_getD : ∀ (xs as : List ℕ) (i : ℕ), i < as.length →
    (maskList xs as).getD i 0 = disjointMask (as.getD i 0) xs
  | _, [], i, h => absurd h (Nat.not_lt_zero i)
  | xs, a :: as, 0, _ => rfl
  | xs, a :: as, i+1, h => by
      simp only [maskList, List.getD_cons_succ]
      exact maskList_getD xs as i (Nat.lt_of_succ_lt_succ h)

/-- The mask of a position: its entry in the list below the length of
the signatures, and the defining expression above it. -/
def maskFun (xs : List ℕ) : ℕ → ℕ :=
  fun v => if v < xs.length then (maskList xs xs).getD v 0 else masksOf xs v

theorem maskFun_eq (xs : List ℕ) : maskFun xs = masksOf xs := by
  funext v
  by_cases h : v < xs.length
  · simp only [maskFun, ite_eq_left h, masksOf, maskList_getD xs xs v h]
  · simp only [maskFun, ite_eq_right h]

/-- The list-backed colour-bounded spoke check. -/
def spokeCheck'' (k d : ℕ) (g : List ℕ) : Bool :=
  ((spokeSignatures k g).all fun x => x != 0) &&
    noClique (maskFun (spokeSignatures k g)) d (2^(spokeSignatures k g).length - 1)

theorem spokeCheck''_eq (k d : ℕ) (g : List ℕ) : spokeCheck'' k d g = spokeCheck' k d g := by
  rw [spokeCheck'', spokeCheck', maskFun_eq]

/-- A certificate of the list-backed search is a certificate of the spoke test. -/
theorem spokeCheck_of_list {k d : ℕ} {g : List ℕ} (ok : spokeCheck'' k d g = true) :
    spokeCheck k d g = true :=
  spokeCheck_of_color (spokeCheck''_eq k d g ▸ ok)

/-- The form a generated page uses. The signatures `xs` of the table are
an explicit list. One declaration equates them with `spokeSignatures k g`
in the kernel, which evaluates the rows and the signatures once. Another
decides the search on the explicit list, which evaluates the masks once.
This keeps each kernel reduction of a table of several hundred maximal
rows inside the memory of the lane; the single `decide` does not. -/
theorem spokeCheck_of_lists {k d : ℕ} {g : List ℕ} {xs : List ℕ}
    (sig : spokeSignatures k g = xs)
    (nz : (xs.all fun x => x != 0) = true)
    (masks : noClique (maskFun xs) d (2^xs.length - 1) = true) :
    spokeCheck k d g = true := by
  refine spokeCheck_of_list (k := k) (d := d) (g := g) ?_
  simp only [spokeCheck'', sig, masks, nz, Bool.and_true]

end Erdos151.ActiveCuts.RowMasks.Color103
