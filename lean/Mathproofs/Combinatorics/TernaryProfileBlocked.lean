import Mathproofs.Combinatorics.TernaryTwoCentreReduction

/-!
# Profiles that block every burning sequence

A burning sequence of length `L` in `H(n,3)` has centres `v₁, …, v_L`; ball `i` has radius
`L - i`. The *profile* of the first three centres (`profileOf`) counts the columns of each
type `aaa, aab, aba, abb, abc`. A profile is `Blocked` when, whatever the first three
centres with that profile and whatever the remaining `L - 3` centres, some word escapes
every ball. `no_cover_of_blocked`: if every profile of `n` columns is blocked, then
`H(n,3)` has no burning sequence of length `L`.

Two ways to block a profile, with `U` the number of words outside the first three balls:

* `blocked_of_volume`: `U` exceeds the volume of balls `4, …, L`.
* `blocked_of_separate`: balls `4, …, 3 + k` are bounded one at a time and the remaining
  balls by their volume `T`. Ball `3 + j` leaves at least `A_j` of the `U` words
  uncovered, so a cover needs `U ≤ Σ (U - A_j) + T`; it fails when
  `(k - 1) U + T < Σ A_j` (`separate_obstruction`). By `exists_histogram_le`, `A_j` is at
  least `outsideFour` for some histogram of the further centre on the `abc` columns.

The two-centre criterion `no_cover_of_two_centre_bound` is the case `k = 2`.
`TernaryProductHistogram` adds a third way.
-/

namespace TwoCentre
open TernaryCover HammingCover PackedBox H12Packed

/-! ## Profiles -/

/-- The profile of three centres: the multiplicities of the column types
`aaa, aab, aba, abb, abc`. -/
def profileOf (a b c : List Digit) : TripleMultiplicity :=
  kindMultiplicity (((zipQuad a b c a).map Prod.fst).map tripleKind)

theorem triples_length (a b c x : List Digit) (hb : b.length = a.length)
    (hc : c.length = a.length) (hx : x.length = a.length) :
    ((zipQuad a b c x).map Prod.fst).length = a.length := by
  have := congrArg List.length (zipQuad_project a b c x hb hc hx).2.2.2
  simpa [hx] using this

theorem profileOf_total (a b c : List Digit) (hb : b.length = a.length)
    (hc : c.length = a.length) :
    (profileOf a b c).1 + (profileOf a b c).2.1 + (profileOf a b c).2.2.1 +
      (profileOf a b c).2.2.2.1 + (profileOf a b c).2.2.2.2 = a.length := by
  unfold profileOf
  rw [kindMultiplicity_total, List.length_map, triples_length a b c a hb hc rfl]

/-- Profile `p` blocks burning sequences of length `L` in `H(n,3)`: for any first three
centres with profile `p` and any `L - 3` further centres, some word lies outside every
ball. -/
def Blocked (n L : Nat) (p : TripleMultiplicity) : Prop :=
  ∀ a b c : List Digit, a.length = n → b.length = n → c.length = n → profileOf a b c = p →
    ∀ rest : List (List Digit), rest.length = L - 3 → (∀ x ∈ rest, x.length = n) →
      ∃ w ∈ words n, over (descendingHammingBalls (a :: b :: c :: rest)) w = false

/-- A burning cover, as a list of centres with descending radii. -/
theorem cover_roster {n L : Nat} (hcov : HasHammingBurningCover n L) :
    ∃ roster : List (List Digit), roster.length = L ∧ (∀ x ∈ roster, x.length = n) ∧
      ∀ w ∈ words n, over (descendingHammingBalls roster) w = true := by
  obtain ⟨center, hcenter, hcover⟩ := hcov
  let roster : List (List Digit) := List.ofFn center
  have hl : roster.length = L := by simp [roster]
  refine ⟨roster, hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    rw [← hi]
    exact hcenter i
  · intro w hw
    obtain ⟨i, hi⟩ := hcover w hw
    let j : Fin roster.length := ⟨i.val, by simpa only [hl] using i.isLt⟩
    apply descendingWitness roster w j
    have hjEq : roster.get j = center i := by
      change (List.ofFn center)[j.val]'(by exact j.isLt) = center i
      rw [List.getElem_ofFn] <;> rfl
    rw [hjEq]
    simpa only [hl] using hi

/-- A word covered by the descending balls of `cs` lies in one of them. -/
theorem descending_witness_of_over : ∀ (cs : List (List Digit)) (w : List Digit),
    over (descendingHammingBalls cs) w = true →
      ∃ i : Fin cs.length, hamming (cs.get i) w ≤ cs.length - 1 - i.val
  | [], _, h => by simp [over, descendingHammingBalls] at h
  | x :: xs, w, h => by
    change (inHammingBall x xs.length w || over (descendingHammingBalls xs) w) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with hx | hxs
    · refine ⟨⟨0, by simp⟩, ?_⟩
      simp only [inHammingBall, decide_eq_true_eq] at hx
      simpa using hx
    · obtain ⟨⟨j, hj⟩, hw⟩ := descending_witness_of_over xs w hxs
      refine ⟨⟨j + 1, by simp only [List.length_cons]; omega⟩, ?_⟩
      simp only [List.get_eq_getElem, List.getElem_cons_succ, List.length_cons] at hw ⊢
      omega

/-- The converse of `cover_roster`: centres whose descending balls cover every word form a
burning cover. -/
theorem cover_of_roster {n L : Nat} {roster : List (List Digit)} (hl : roster.length = L)
    (hc : ∀ x ∈ roster, x.length = n)
    (hp : ∀ w ∈ words n, over (descendingHammingBalls roster) w = true) :
    HasHammingBurningCover n L := by
  subst hl
  exact ⟨fun i => roster.get i, fun i => hc _ (List.get_mem roster i),
    fun w hw => descending_witness_of_over roster w (hp w hw)⟩

/-- **Blocked profiles.** If every profile of `n` columns blocks burning sequences of
length `L`, then `H(n,3)` has none. -/
theorem no_cover_of_blocked (n L : Nat) (hL : 3 ≤ L)
    (h : ∀ x a b c d : Nat, x + a + b + c + d = n → Blocked n L (x, a, b, c, d)) :
    ¬ HasHammingBurningCover n L := by
  intro hcov
  obtain ⟨roster, hl, hc, hp⟩ := cover_roster hcov
  match roster, hl, hc, hp with
  | a :: b :: c :: rest, hl, hc, hp =>
    have ha : a.length = n := hc a (by simp)
    have hb : b.length = n := hc b (by simp)
    have hcc : c.length = n := hc c (by simp)
    rcases hprof : profileOf a b c with ⟨x, ya, yb, yc, yd⟩
    have htot := profileOf_total a b c (hb.trans ha.symm) (hcc.trans ha.symm)
    rw [hprof, ha] at htot
    obtain ⟨w, hw, hout⟩ := h x ya yb yc yd htot a b c ha hb hcc hprof rest
      (by simp only [List.length_cons] at hl; omega) (fun z hz => hc z (by simp [hz]))
    rw [hp w hw] at hout
    exact Bool.noConfusion hout
  | [], hl, _, _ => simp at hl; omega
  | [_], hl, _, _ => simp at hl; omega
  | [_, _], hl, _, _ => simp at hl; omega

/-! ## The volume test -/

theorem descending_three (a b c : List Digit) (rest : List (List Digit)) (L : Nat)
    (hL : 3 ≤ L) (h : rest.length = L - 3) :
    descendingHammingBalls (a :: b :: c :: rest) =
      [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)] ++
        descendingHammingBalls rest := by
  show inHammingBall a (rest.length + 1 + 1) :: inHammingBall b (rest.length + 1) ::
    inHammingBall c rest.length :: descendingHammingBalls rest = _
  rw [show rest.length + 1 + 1 = L - 1 by omega, show rest.length + 1 = L - 2 by omega, h]
  rfl

/-- A word that some Boolean test rejects, unless the test accepts every word. -/
theorem exists_false_of_not_all {α : Type} {xs : List α} {P : α → Bool}
    (h : ¬ ∀ x ∈ xs, P x = true) : ∃ x ∈ xs, P x = false :=
  Classical.byContradiction fun hne => h fun x hx => by
    cases hP : P x
    · exact absurd ⟨x, hx, hP⟩ hne
    · rfl

/-- The converse of `no_cover_of_blocked`: if `H(n,3)` has no burning sequence of length
`L`, every profile is blocked. -/
theorem blocked_of_no_cover {n L : Nat} (hL : 3 ≤ L) (h : ¬ HasHammingBurningCover n L)
    (p : TripleMultiplicity) : Blocked n L p := by
  intro a b c ha hb hc _ rest hrest hlen
  apply exists_false_of_not_all
  intro hall
  apply h
  refine cover_of_roster (roster := a :: b :: c :: rest) ?_ ?_ hall
  · simp only [List.length_cons]
    omega
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ha
    · exact hb
    · exact hc
    · exact hlen x hx

theorem outsideThree_profile {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {a b c : List Digit}
    (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) :
    count (outside [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)])
      (words n) = outsideThree n L (profileOf a b c) :=
  outsideThree_eq n L hL hLn a b c ha hb hc

/-- **Volume test.** -/
theorem blocked_of_volume {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {p : TripleMultiplicity}
    (h : (ballSlice n 0 (L-3)).sum < outsideThree n L p) : Blocked n L p := by
  intro a b c ha hb hc hprof rest hrest hlen
  have hU := outsideThree_profile hL hLn ha hb hc
  rw [hprof] at hU
  have hcap : capacities (words n) (descendingHammingBalls rest) =
      (ballSlice n 0 (L-3)).sum := by
    rw [descending_capacity n rest hlen, hrest]
  have hno := prefix_obstruction (words n)
    [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)]
    (descendingHammingBalls rest) (by rw [hcap, hU]; exact h)
  apply exists_false_of_not_all
  intro hall
  apply hno
  intro w hw
  have hw' := hall w hw
  rw [descending_three a b c rest L hL hrest] at hw'
  simpa [over, List.any_append, or_assoc] using hw'

/-! ## Further balls one at a time -/

/-- Of the points outside `pre`, the balls `fs` cover at most `Σ (U - A_f)`, where `A_f`
counts the points outside `pre` and `f`. -/
theorem count_outside_and_over {α : Type} (xs : List α) (pre : List (α → Bool)) :
    ∀ fs : List (α → Bool),
      count (fun x => outside pre x && over fs x) xs +
          (fs.map fun f => count (outside (pre ++ [f])) xs).sum ≤
        fs.length * count (outside pre) xs
  | [] => by
    have e : (fun x => outside pre x && over ([] : List (α → Bool)) x) = fun _ => false := by
      funext x
      simp [over]
    simp [e, count_false]
  | f :: fs => by
    have ih := count_outside_and_over xs pre fs
    have hf := count_outside_covered xs pre f
    have e : (fun x => outside pre x && over (f :: fs) x) =
        fun x => (outside pre x && f x) || (outside pre x && over fs x) := by
      funext x
      simp only [over, List.any_cons]
      cases outside pre x <;> simp
    have hor := count_or_le (fun x => outside pre x && f x)
      (fun x => outside pre x && over fs x) xs
    rw [e]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    generalize fs.length * count (outside pre) xs = K at ih ⊢
    omega

/-- **Separate-centres obstruction.** The points outside `pre` must be covered by the balls
`fs` or by `tail`. If the balls `fs` leave too many of them outside, no cover exists. -/
theorem separate_obstruction {α : Type} (xs : List α) (pre fs tail : List (α → Bool))
    (h : (fs.length - 1) * count (outside pre) xs + capacities xs tail <
      (fs.map fun f => count (outside (pre ++ [f])) xs).sum) :
    ¬ ∀ x ∈ xs, (over pre x || (over fs x || over tail x)) = true := by
  intro hall
  have hmon : count (outside pre) xs ≤
      count (fun x => (outside pre x && over fs x) || over tail x) xs := by
    apply count_mono
    intro x hx ho
    have hx' := hall x hx
    have hp : over pre x = false := by simpa [outside] using ho
    rw [hp, Bool.false_or] at hx'
    simp only [outside, hp, Bool.not_false, Bool.true_and]
    exact hx'
  have h1 := count_or_le (fun x => outside pre x && over fs x) (over tail) xs
  have h2 := count_over_le xs tail
  have h3 := count_outside_and_over xs pre fs
  cases hk : fs.length with
  | zero =>
    rw [hk] at h
    have hnil : fs = [] := List.eq_nil_of_length_eq_zero hk
    subst hnil
    simp at h
  | succ k =>
    rw [hk, Nat.succ_sub_one] at h
    rw [hk, Nat.succ_mul] at h3
    generalize k * count (outside pre) xs = K at h h3
    omega

/-- Balls around the centres `cs`, with radii `|cs| - 1 + s, …, 1 + s, s`. -/
def ballsAbove (s : Nat) : List (List Digit) → List (List Digit → Bool)
  | [] => []
  | x :: xs => inHammingBall x (xs.length + s) :: ballsAbove s xs

theorem ballsAbove_length (s : Nat) : ∀ cs : List (List Digit), (ballsAbove s cs).length = cs.length
  | [] => rfl
  | _ :: cs => by simp [ballsAbove, ballsAbove_length s cs]

theorem descending_append (xs ys : List (List Digit)) :
    descendingHammingBalls (xs ++ ys) = ballsAbove ys.length xs ++ descendingHammingBalls ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show inHammingBall x (xs ++ ys).length :: descendingHammingBalls (xs ++ ys) = _
    rw [ih, List.length_append]
    rfl

theorem sumTo_succ_left (f : Nat → Nat) : ∀ m, sumTo f (m + 1) = f 0 + sumTo (fun j => f (j + 1)) m
  | 0 => by simp [sumTo]
  | m + 1 => by
    rw [sumTo, sumTo_succ_left f m, sumTo]
    omega

theorem sumTo_congr_lt {f g : Nat → Nat} : ∀ {m : Nat}, (∀ j, j < m → f j = g j) →
    sumTo f m = sumTo g m
  | 0, _ => rfl
  | m + 1, h => by
    rw [sumTo, sumTo, sumTo_congr_lt (fun j hj => h j (by omega)), h m (by omega)]

/-- Each further ball leaves at least `outsideFour` words, for some `abc` histogram. -/
theorem further_balls_bound {n L : Nat} (hLn : L ≤ n) {a b c : List Digit}
    (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) (s : Nat) :
    ∀ (cs : List (List Digit)) (t0 : Nat), (∀ x ∈ cs, x.length = n) → 3 ≤ t0 →
      t0 + cs.length + s = L →
      ∃ hs : Nat → Split, (∀ j, j < cs.length → hs j ∈ splits (profileOf a b c).2.2.2.2) ∧
        sumTo (fun j => outsideFour n L (t0 + j) (profileOf a b c) (hs j)) cs.length ≤
          ((ballsAbove s cs).map fun f => count (outside
            ([inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)] ++ [f]))
              (words n)).sum
  | [], _, _, _, _ => ⟨fun _ => (0, 0, 0), fun _ h => absurd h (Nat.not_lt_zero _), by simp [sumTo]⟩
  | x :: xs, t0, hlen, ht0, hsum => by
    have hx : x.length = n := hlen x (by simp)
    obtain ⟨hs, hmem, hle⟩ := further_balls_bound hLn ha hb hc s xs (t0 + 1)
      (fun z hz => hlen z (by simp [hz])) (by omega) (by simp only [List.length_cons] at hsum; omega)
    have hcount := count_outside_three_and n L t0 (xs.length + s) (by omega) hLn
      (by simp only [List.length_cons] at hsum; omega) a b c x ha hb hc hx
    obtain ⟨h0, h0mem, h0le⟩ :=
      exists_histogram_le (inBox (capsT n L t0)) (capsT n L t0) (inBox_iff _) (zipQuad a b c x)
    have hfst := zipQuad_fst a b c a x rfl (hx.trans ha.symm)
    rw [← hfst] at h0mem h0le
    refine ⟨fun j => if j = 0 then h0 else hs (j - 1), ?_, ?_⟩
    · intro j hj
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true]
        exact h0mem
      · simp only [hj0, ite_false]
        exact hmem (j - 1) (by simp only [List.length_cons] at hj; omega)
    · simp only [List.length_cons, ballsAbove, List.map_cons, List.sum_cons]
      rw [sumTo_succ_left]
      simp only [Nat.add_zero, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      have hshift : sumTo (fun j => outsideFour n L (t0 + (j + 1)) (profileOf a b c) (hs j))
          xs.length = sumTo (fun j => outsideFour n L (t0 + 1 + j) (profileOf a b c) (hs j))
            xs.length := sumTo_congr_lt fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j]
      rw [hshift]
      have h0le' : outsideFour n L t0 (profileOf a b c) h0 ≤ count (outside
          ([inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)] ++
            [inHammingBall x (xs.length + s)])) (words n) := by
        rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, hcount]
        exact h0le
      exact Nat.add_le_add h0le' hle

/-- **Separate test.** Balls `4, …, 3 + k` one at a time, every later ball by volume. -/
theorem blocked_of_separate {n L k : Nat} (hkL : 3 + k ≤ L) (hLn : L ≤ n)
    {p : TripleMultiplicity}
    (h : ∀ hs : Nat → Split, (∀ j, j < k → hs j ∈ splits p.2.2.2.2) →
      (k - 1) * outsideThree n L p + (ballSlice n 0 (L - 3 - k)).sum <
        sumTo (fun j => outsideFour n L (3 + j) p (hs j)) k) :
    Blocked n L p := by
  intro a b c ha hb hc hprof rest hrest hlen
  subst hprof
  have hsplit : rest = rest.take k ++ rest.drop k := (List.take_append_drop k rest).symm
  have htake : (rest.take k).length = k := by rw [List.length_take]; omega
  have hdrop : (rest.drop k).length = L - 3 - k := by rw [List.length_drop]; omega
  obtain ⟨hs, hmem, hle⟩ := further_balls_bound hLn ha hb hc (L - 3 - k) (rest.take k) 3
    (fun z hz => hlen z (List.mem_of_mem_take hz)) (Nat.le_refl 3) (by omega)
  rw [htake] at hmem hle
  have hlt := h hs hmem
  have hU := outsideThree_profile (by omega) hLn ha hb hc
  have hcap : capacities (words n) (descendingHammingBalls (rest.drop k)) =
      (ballSlice n 0 (L - 3 - k)).sum := by
    rw [descending_capacity n (rest.drop k) (fun z hz => hlen z (List.mem_of_mem_drop hz)), hdrop]
  have hno := separate_obstruction (words n)
    [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3)]
    (ballsAbove (L - 3 - k) (rest.take k)) (descendingHammingBalls (rest.drop k))
    (by rw [ballsAbove_length, htake, hU, hcap]; omega)
  apply exists_false_of_not_all
  intro hall
  apply hno
  intro w hw
  have hw' := hall w hw
  rw [descending_three a b c rest L (by omega) hrest, hsplit, descending_append, hdrop] at hw'
  simpa [over, List.any_append, or_assoc] using hw'

/-! ## The two-centre criterion -/

/-- **Two-centre criterion.** Suppose every profile `(x, a, b, c, d)` of `n` columns
either leaves more words outside the first three balls than the volume of the last
`L - 3` balls, or leaves so many words outside balls 4 and 5 that
`U + T < A(h) + B(h')` for every pair of `abc` histograms. Then `H(n,3)` has no burning
sequence of length `L`. -/
theorem no_cover_of_two_centre_bound (n L : Nat) (hL : 5 ≤ L) (hLn : L ≤ n)
    (hcert : ∀ x a b c d : Nat, x + a + b + c + d = n →
      (ballSlice n 0 (L-3)).sum < outsideThree n L (x, a, b, c, d) ∨
      ∀ hA ∈ splits d, ∀ hB ∈ splits d,
        outsideThree n L (x, a, b, c, d) + (ballSlice n 0 (L-5)).sum <
          outsideFour n L 3 (x, a, b, c, d) hA + outsideFour n L 4 (x, a, b, c, d) hB) :
    ¬ HasHammingBurningCover n L := by
  apply no_cover_of_blocked n L (by omega)
  intro x a b c d hp
  rcases hcert x a b c d hp with hvol | htwo
  · exact blocked_of_volume (by omega) hLn hvol
  · apply blocked_of_separate (k := 2) (by omega) hLn
    intro hs hmem
    have e : sumTo (fun j => outsideFour n L (3 + j) (x, a, b, c, d) (hs j)) 2 =
        outsideFour n L 3 (x, a, b, c, d) (hs 0) + outsideFour n L 4 (x, a, b, c, d) (hs 1) := by
      simp [sumTo]
    rw [e, show L - 3 - 2 = L - 5 by omega, Nat.one_mul]
    exact htwo (hs 0) (hmem 0 (by omega)) (hs 1) (hmem 1 (by omega))

end TwoCentre

#print axioms TwoCentre.no_cover_of_blocked
#print axioms TwoCentre.blocked_of_no_cover
#print axioms TwoCentre.blocked_of_volume
#print axioms TwoCentre.blocked_of_separate
#print axioms TwoCentre.no_cover_of_two_centre_bound
