import Mathproofs.Combinatorics.TernaryFourBallReduction

/-!
# A two-centre criterion against short burning sequences in `H(n,3)`

`FourBall.no_cover_of_fine_bound` compares the words outside the first four balls of a
burning sequence with the volume of all remaining balls. In dimensions 15, 18, 21 and 24
that comparison is too weak (`FourBall.fineBoundFails_15` and its siblings). This file
proves the sharper criterion that pull request #296 uses in dimensions 15 and 18.

Let a burning sequence of length `L` in `H(n,3)` have centres `v₁, …, v_L`, ball `i`
having radius `L - i`. Write `U` for the number of words outside the first three balls,
`A` for those that are also outside ball 4, and `B` for those that are also outside
ball 5. Ball 4 covers at most `U - A` words outside the first three balls, ball 5 at most
`U - B`, and balls `6, …, L` at most their total volume `T`. A cover therefore needs
`U ≤ (U - A) + (U - B) + T`, that is `A + B ≤ U + T` (`two_centre_obstruction`). It also
needs `U` to be at most the volume of balls `4, …, L` (`prefix_obstruction`).

* `U` depends only on the *profile* of the first three centres: the multiplicities of the
  column types `aaa, aab, aba, abb, abc` (`outsideThree_eq`).
* On a column where the first three centres do not use three distinct symbols, moving the
  fourth centre to a symbol that none of them uses there can only shrink `A`
  (`refineKind_mass`, from the supermodularity lemmas of `HammingBurningCaseReduction`).
  Afterwards `A` depends only on the profile and on the histogram `h` of the fourth
  centre's symbols on the `abc` columns (`exists_histogram_le`). The same holds for `B`
  and the fifth centre.

`TernaryProfileBlocked` turns these counts into criteria: the volume test, balls considered
one at a time (`blocked_of_separate`), and the two-centre criterion
`no_cover_of_two_centre_bound`. Each profile must either leave more words outside the first
three balls than balls `4, …, L` can hold, or satisfy `U + T < A(h) + B(h')` for all
histograms `h` and `h'`.
-/

namespace TwoCentre
open TernaryCover HammingCover PackedBox H12Packed

/-! ## Counting -/

theorem count_split {α : Type} (p q : α → Bool) (xs : List α) :
    count p xs = count (fun x => p x && q x) xs + count (fun x => p x && !q x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : bit (p x) = bit (p x && q x) + bit (p x && !q x) := by
      cases p x <;> cases q x <;> rfl
    simp only [count]
    omega

theorem outside_snoc {α : Type} (pre : List (α → Bool)) (f : α → Bool) (x : α) :
    outside (pre ++ [f]) x = (outside pre x && !f x) := by
  simp only [outside, over, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.not_or]

/-- Of the points outside `pre`, those that `f` covers number `|outside pre|` minus
`|outside (pre ++ [f])|`. -/
theorem count_outside_covered {α : Type} (xs : List α) (pre : List (α → Bool))
    (f : α → Bool) :
    count (fun x => outside pre x && f x) xs + count (outside (pre ++ [f])) xs =
      count (outside pre) xs := by
  have e : outside (pre ++ [f]) = fun x => outside pre x && !f x := funext (outside_snoc pre f)
  rw [e, ← count_split]

/-- **Two-centre obstruction.** The points outside `pre` must be covered by `f`, by `g` or
by `tail`. If `f` and `g` leave too many of them outside, no cover exists. -/
theorem two_centre_obstruction {α : Type} (xs : List α) (pre : List (α → Bool))
    (f g : α → Bool) (tail : List (α → Bool))
    (h : count (outside pre) xs + capacities xs tail <
      count (outside (pre ++ [f])) xs + count (outside (pre ++ [g])) xs) :
    ¬ ∀ x ∈ xs, (over pre x || (f x || (g x || over tail x))) = true := by
  intro hall
  have hf := count_outside_covered xs pre f
  have hg := count_outside_covered xs pre g
  have hmon : count (outside pre) xs ≤
      count (fun x => (outside pre x && f x) || ((outside pre x && g x) || over tail x)) xs := by
    apply count_mono
    intro x hx ho
    have hx' := hall x hx
    have hp : over pre x = false := by simpa [outside] using ho
    rw [hp, Bool.false_or] at hx'
    simp only [outside, hp, Bool.not_false, Bool.true_and]
    exact hx'
  have h1 : count (fun x => (outside pre x && f x) || ((outside pre x && g x) || over tail x))
      xs ≤ count (fun x => outside pre x && f x) xs +
        count (fun x => (outside pre x && g x) || over tail x) xs := count_or_le _ _ xs
  have h2 : count (fun x => (outside pre x && g x) || over tail x) xs ≤
      count (fun x => outside pre x && g x) xs + count (over tail) xs := count_or_le _ _ xs
  have h3 := count_over_le xs tail
  omega

/-! ## Moving the fourth centre -/

/-- The `aaa` companion of `refineFourth_aab`: on a column `(a, a, a)`, a fourth symbol
other than `a` gives the smallest outside count. -/
theorem refineFourth_aaa (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List (Triple × Digit)) (d : Digit) (s : Vec 4) :
    mass bumpFour accept ((representative .aaa,.b)::cs) s ≤
    mass bumpFour accept ((representative .aaa,d)::cs) s := by
  let f := mass bumpFour accept cs
  cases d
  · change f (plus s (v4 1 1 1 0)) + f (plus s (v4 0 0 0 1)) + f (plus s (v4 0 0 0 0)) ≤
      f (plus s (v4 1 1 1 1)) + f (plus s (v4 0 0 0 0)) + f (plus s (v4 0 0 0 0))
    have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 1 1 1 0) (v4 0 0 0 1)
      (v4_disj 1 1 1 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide)) s
    simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · exact Nat.le_refl _
  · change f (plus s (v4 1 1 1 0)) + f (plus s (v4 0 0 0 1)) + f (plus s (v4 0 0 0 0)) ≤
      f (plus s (v4 1 1 1 0)) + f (plus s (v4 0 0 0 0)) + f (plus s (v4 0 0 0 1))
    omega

/-- The counter step of a normalized column. -/
def stepQ (k : QuadKind) : Digit → Vec 4 := bump4 (quadRepresentative k)

/-- Move the fourth centre, on a column where the first three centres do not use three
distinct symbols, to a symbol none of them uses there. -/
def refineKind : QuadKind → QuadKind
  | (.aaa, _) => (.aaa, .b)
  | (.aab, _) => (.aab, .c)
  | (.aba, _) => (.aba, .c)
  | (.abb, _) => (.abb, .c)
  | (.abc, d) => (.abc, d)

theorem mass_stepQ_cons (accept : Vec 4 → Bool) (k : QuadKind) (ks : List QuadKind)
    (s : Vec 4) :
    mass stepQ accept (k :: ks) s =
      mass bumpFour accept (quadRepresentative k :: ks.map quadRepresentative) s := by
  show _ = mass bumpFour accept ((k :: ks).map quadRepresentative) s
  rw [mass_map_local]
  rfl

theorem refineKind_head (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (ks : List QuadKind) (k : QuadKind) (s : Vec 4) :
    mass stepQ accept (refineKind k :: ks) s ≤ mass stepQ accept (k :: ks) s := by
  rw [mass_stepQ_cons, mass_stepQ_cons]
  rcases k with ⟨t, d⟩
  cases t
  · exact refineFourth_aaa accept cap hcap _ d s
  · exact refineFourth_aab accept cap hcap _ d s
  · exact refineFourth_aba accept cap hcap _ d s
  · exact refineFourth_abb accept cap hcap _ d s
  · exact Nat.le_refl _

theorem refineKind_mass (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i) (ks : List QuadKind) :
    ∀ s, mass stepQ accept (ks.map refineKind) s ≤ mass stepQ accept ks s := by
  induction ks with
  | nil => intro s; exact Nat.le_refl _
  | cons k ks ih =>
    intro s
    apply Nat.le_trans (refineKind_head accept cap hcap (ks.map refineKind) k s)
    exact prefix_preserves_mass_le stepQ accept [k] _ _ ih s

/-! ## Grouping columns -/

/-- Normalized columns grouped by type and fourth symbol. -/
def grouped (ks : List QuadKind) : List QuadKind :=
  quadBlock .aaa (fourthCounts ks .aaa) ++ quadBlock .aab (fourthCounts ks .aab) ++
    quadBlock .aba (fourthCounts ks .aba) ++ quadBlock .abb (fourthCounts ks .abb) ++
    quadBlock .abc (fourthCounts ks .abc)

theorem perm_grouped (ks : List QuadKind) : ks.Perm (grouped ks) := by
  apply List.perm_iff_count.mpr
  intro x
  rcases x with ⟨k, d⟩
  cases k <;> cases d <;>
    simp [grouped, quadBlock, fourthCounts, List.count_append, List.count_replicate]

/-- The refined columns of a profile `p = (aaa, aab, aba, abb, abc)` of the first three
centres when the fourth centre has symbol histogram `h` on the `abc` columns. The last
entry of `p` is not used: `h` describes those columns. -/
def blocks (p : TripleMultiplicity) (h : Split) : List QuadKind :=
  List.replicate p.1 (.aaa, .b) ++ List.replicate p.2.1 (.aab, .c) ++
    List.replicate p.2.2.1 (.aba, .c) ++ List.replicate p.2.2.2.1 (.abb, .c) ++
    quadBlock .abc h

theorem replicate_three {α : Type} (x : α) (s : Split) :
    List.replicate s.1 x ++ List.replicate s.2.1 x ++ List.replicate s.2.2 x =
      List.replicate (s.1 + s.2.1 + s.2.2) x := by
  rw [replicate_split, replicate_split]

theorem grouped_refine (ks : List QuadKind) :
    (grouped ks).map refineKind =
      blocks (kindMultiplicity (ks.map Prod.fst)) (fourthCounts ks .abc) := by
  simp only [grouped, blocks, kindMultiplicity, quadBlock, List.map_append,
    List.map_replicate, refineKind]
  rw [← fourthCounts_sum ks .aaa, ← fourthCounts_sum ks .aab, ← fourthCounts_sum ks .aba,
    ← fourthCounts_sum ks .abb, ← replicate_three, ← replicate_three, ← replicate_three,
    ← replicate_three]

/-- **Normalization.** Four centres leave at least as many words outside their balls as
the refined columns of the first three centres' profile, for the fourth centre's histogram
on the `abc` columns. -/
theorem exists_histogram_le (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i) (cols : List QuadColumn) :
    ∃ h ∈ splits (kindMultiplicity ((cols.map Prod.fst).map tripleKind)).2.2.2.2,
      mass stepQ accept (blocks (kindMultiplicity ((cols.map Prod.fst).map tripleKind)) h)
          (fun _ => 0) ≤ mass bump4 accept cols (fun _ => 0) := by
  refine ⟨fourthCounts (cols.map quadKind) .abc, ?_, ?_⟩
  · rw [← firstKind_map_quadKind]
    exact mem_splits_of_sum (fourthCounts_sum (cols.map quadKind) .abc)
  · rw [← firstKind_map_quadKind, ← grouped_refine,
      ← mass_perm stepQ accept ((perm_grouped (cols.map quadKind)).map refineKind)]
    exact Nat.le_trans (refineKind_mass accept cap hcap (cols.map quadKind) _)
      (Nat.le_of_eq (normalize_quad_columns accept cols _).symm)

/-! ## Words outside the first three balls -/

theorem zipQuad_fst (a b c d e : List Digit) (hd : d.length = a.length)
    (he : e.length = a.length) :
    (zipQuad a b c d).map Prod.fst = (zipQuad a b c e).map Prod.fst := by
  induction a generalizing b c d e with
  | nil => rfl
  | cons x xs ih =>
    cases d with
    | nil => simp at hd
    | cons u us =>
      cases e with
      | nil => simp at he
      | cons v vs =>
        cases b with
        | nil => rfl
        | cons y ys =>
          cases c with
          | nil => rfl
          | cons z zs =>
            simp only [zipQuad, List.map_cons]
            rw [ih ys zs us vs (by simpa using hd) (by simpa using he)]

/-- With the first centre repeated as the fourth, every column has fourth symbol `a`. -/
theorem zipQuad_self_kinds (a b c : List Digit) :
    (zipQuad a b c a).map quadKind =
      (((zipQuad a b c a).map Prod.fst).map tripleKind).map fun k => (k, .a) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [zipQuad, List.map_cons, ih]
        simp [quadKind, normalizedFourth]

theorem v4_congr {a b c d a' b' c' d' : Nat} (h0 : a = a') (h1 : b = b') (h2 : c = c')
    (h3 : d = d') : v4 a b c d = v4 a' b' c' d' := by
  subst h0 h1 h2 h3
  rfl

/-- Agreement caps of the first three balls of a length-`L` burning sequence in `H(n,3)`,
and of one more ball of radius `L - 1 - t`. -/
def capsT (n L t : Nat) : Vec 4 := v4 (n-L) (n-L+1) (n-L+2) (n-L+t)

/-- The words outside the first three balls and a ball of radius `r = L - 1 - t`. -/
theorem count_outside_three_and (n L t r : Nat) (hL : 3 ≤ L) (hLn : L ≤ n) (hr : r + t + 1 = L)
    (a b c x : List Digit) (ha : a.length = n) (hb : b.length = n) (hc : c.length = n)
    (hx : x.length = n) :
    count (outside [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3),
      inHammingBall x r]) (words n) =
      mass bump4 (inBox (capsT n L t)) (zipQuad a b c x) (fun _ => 0) := by
  rw [FourBall.count_outside_quad n (L-1) (L-2) (L-3) r (by omega) (by omega) (by omega)
    (by omega) a b c x ha hb hc hx]
  congr 2
  exact v4_congr (by omega) (by omega) (by omega) (by omega)

/-- The words outside the first three balls, for a profile `p` of the first three
centres. The fourth counter repeats the first and never binds. -/
def outsideThree (n L : Nat) (p : TripleMultiplicity) : Nat :=
  mass stepQ (inBox (capsT n L 0)) ((groupedKinds p).map fun k => (k, .a)) (fun _ => 0)

/-- The words outside the first three balls and a ball of radius `L - 1 - t`, for the
refined columns of profile `p` and `abc` histogram `h` of the further centre. -/
def outsideFour (n L t : Nat) (p : TripleMultiplicity) (h : Split) : Nat :=
  mass stepQ (inBox (capsT n L t)) (blocks p h) (fun _ => 0)

theorem outsideThree_eq (n L : Nat) (hL : 3 ≤ L) (hLn : L ≤ n) (a b c : List Digit)
    (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) :
    count (outside [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)])
      (words n) =
      outsideThree n L (kindMultiplicity (((zipQuad a b c a).map Prod.fst).map tripleKind)) := by
  have hdup : outside [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)] =
      outside [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3),
        inHammingBall a (L-1)] := by
    funext w
    show _ = outside ([inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)] ++
      [inHammingBall a (L-1)]) w
    rw [outside_snoc]
    cases h : inHammingBall a (L-1) w <;> simp [outside, over, h]
  rw [hdup, count_outside_three_and n L 0 (L-1) hL hLn (by omega) a b c a ha hb hc ha,
    normalize_quad_columns, zipQuad_self_kinds]
  exact mass_perm _ _ ((kinds_perm_grouped _).map _) _

theorem kindMultiplicity_total (xs : List TripleKind) :
    (kindMultiplicity xs).1 + (kindMultiplicity xs).2.1 + (kindMultiplicity xs).2.2.1 +
      (kindMultiplicity xs).2.2.2.1 + (kindMultiplicity xs).2.2.2.2 = xs.length := by
  have h := (kinds_perm_grouped xs).length_eq
  simp only [groupedKinds, kindMultiplicity, List.length_append, List.length_replicate] at h ⊢
  omega

end TwoCentre

#print axioms TwoCentre.exists_histogram_le
