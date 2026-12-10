import Mathproofs.Combinatorics.TernaryProfileBlocked
import Mathproofs.Combinatorics.TernaryBlockProduct

/-!
# Product histograms: blocking a profile with a structured set of words

This is the method of pull request #296 in dimension 21. Fix the first three centres
`a, b, c` of a burning sequence. On each column, relabel the symbols so that the three
centres read as the representative of the column's type (`relabel`: the first centre
becomes `a`). Choose, for every type `K`, a symbol histogram `m K` of the right size, and
let `S` be the set of words whose relabeled letters on the columns of type `K` have
symbol counts `m K` (`inS`).

* If the histograms keep the agreements with the first three centres within the caps of
  the first three balls, `S` lies outside those balls (`agree_first`, `agree_second`,
  `agree_third`).
* A further centre `e` meets `S` in a ball of radius `r` in exactly
  `tail (n - r) (D_aaa * D_aab * D_aba * D_abb * D_abc)` words, where `*` is convolution
  and `D_K = distL (m K) h_K` is the agreement distribution of one block for the symbol
  counts `h_K` of `e` on the columns of type `K` (`count_S_ball`). In particular
  `|S| = ∏ (sum of D_K)`.

The proof of `count_S_ball` relabels the words column by column (`count_relabel`), then
splits off the columns of one type at a time with the type-independent block counting of
`TernaryBlockProduct` (`count_interleave`, `count_inProduct`), the five types being the
block labels.

`blocked_of_product`: if every further ball meets `S` in at most `bound i` words, whatever
the further centre, and `Σ bound i < |S|`, then the profile is blocked. It is the case
`S = inS` of `blocked_of_testSet`, which accepts any set of words missing the first three
balls.
`TernaryProductCheck` supplies those bounds from kernel-checked packed certificates.
-/

namespace ProductHist
open TernaryCover HammingCover TernaryContingency TernaryNumericRows PackedConv BlockDist
open BlockProduct TwoCentre
open ExactPairConvolution (weighted weighted_append weighted_map weighted_congr)

/-! ## Relabeling the columns of the first three centres -/

/-- The first symbol of `(y, z)` that differs from `x`; on a constant column, the smallest
symbol other than `x`. -/
def secondSymbol (t : Triple) : Digit :=
  if t.2.1 ≠ t.1 then t.2.1 else if t.2.2 ≠ t.1 then t.2.2 else if t.1 = .a then .b else .a

/-- The relabeling of one column: the first centre's symbol becomes `a`, `secondSymbol`
becomes `b` and the remaining symbol `c`. -/
def relabel (t : Triple) (d : Digit) : Digit :=
  if d = t.1 then .a else if d = secondSymbol t then .b else .c

theorem sum3_relabel (t : Triple) (f : Digit → Nat) :
    sum3 (fun d => f (relabel t d)) = sum3 f := by
  obtain ⟨x, y, z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [sum3, relabel, secondSymbol] <;> omega

theorem relabel_inj (t : Triple) (d d' : Digit) :
    decide (relabel t d = relabel t d') = decide (d = d') := by
  obtain ⟨x, y, z⟩ := t
  cases x <;> cases y <;> cases z <;> cases d <;> cases d' <;> decide

/-- After relabeling, the first three centres read as the representative of the column's
type. -/
theorem relabel_rep (t : Triple) :
    relabel t t.1 = (representative (tripleKind t)).1 ∧
      relabel t t.2.1 = (representative (tripleKind t)).2.1 ∧
      relabel t t.2.2 = (representative (tripleKind t)).2.2 := by
  obtain ⟨x, y, z⟩ := t
  cases x <;> cases y <;> cases z <;> decide

/-- Relabel a word column by column. -/
def relabelWord : List Triple → List Digit → List Digit
  | t :: ts, d :: ds => relabel t d :: relabelWord ts ds
  | _, _ => []

/-- Relabeling permutes the words. -/
theorem count_relabel : ∀ (ts : List Triple) (P : List Digit → Bool),
    count (fun w => P (relabelWord ts w)) (words ts.length) = count P (words ts.length)
  | [], _ => rfl
  | t :: ts, P => by
    rw [List.length_cons, count_words_succ, count_words_succ]
    have ih : ∀ d, count (fun w => P (relabelWord (t :: ts) (d :: w))) (words ts.length) =
        count (fun w => P (relabel t d :: w)) (words ts.length) :=
      fun d => count_relabel ts (fun w => P (relabel t d :: w))
    simp only [ih]
    exact sum3_relabel t (fun d => count (fun w => P (d :: w)) (words ts.length))

/-- Relabeling preserves agreements. -/
theorem agreeW_relabel : ∀ (ts : List Triple) (e w : List Digit), e.length = ts.length →
    w.length = ts.length → agreeW e w = agreeW (relabelWord ts e) (relabelWord ts w)
  | [], [], [], _, _ => rfl
  | t :: ts, x :: e, y :: w, he, hw => by
    have ih := agreeW_relabel ts e w (by simpa using he) (by simpa using hw)
    simp only [agreeW, pairMass, relabelWord] at ih ⊢
    rw [relabel_inj, ih]
  | [], _ :: _, _, he, _ => by simp at he
  | [], [], _ :: _, _, hw => by simp at hw
  | _ :: _, [], _, he, _ => by simp at he
  | _ :: _, _ :: _, [], _, hw => by simp at hw

/-! ## Columns by type -/

/-- A normalized column: the type of the first three centres' column, and the relabeled
symbol of a further centre. -/
abbrev NCol := TripleKind × Digit

/-! ## The product set of three centres -/

def allKinds : List TripleKind := [.aaa, .aab, .aba, .abb, .abc]

theorem allKinds_nodup : allKinds.Nodup := by decide

theorem mem_allKinds (K : TripleKind) : K ∈ allKinds := by
  cases K <;> decide

/-- The columns of the first three centres. -/
def triplesOf (a b c : List Digit) : List Triple := (zipQuad a b c a).map Prod.fst

/-- The normalized columns for a further centre `e`. -/
def ncolsOf (a b c e : List Digit) : List NCol :=
  (zipQuad a b c e).map fun q => (tripleKind q.1, relabel q.1 q.2)

/-- The product set `S`: after relabeling, the letters on the columns of each type `K` have
symbol counts `m K`. -/
def inS (a b c : List Digit) (m : TripleKind → ColorCounts) (w : List Digit) : Bool :=
  allKinds.all fun K =>
    decide (wordCounts (selectT (kindMask K (ncolsOf a b c a)) (relabelWord (triplesOf a b c) w)) =
      m K)

theorem ncolsOf_length (a b c e : List Digit) (hb : b.length = a.length)
    (hc : c.length = a.length) (he : e.length = a.length) :
    (ncolsOf a b c e).length = a.length := by
  unfold ncolsOf
  rw [List.length_map, ← List.length_map (f := Prod.fst)]
  exact triples_length a b c e hb hc he

theorem triplesOf_length (a b c : List Digit) (hb : b.length = a.length)
    (hc : c.length = a.length) : (triplesOf a b c).length = a.length :=
  triples_length a b c a hb hc rfl

theorem ncolsOf_fst (a b c e : List Digit) (he : e.length = a.length) :
    (ncolsOf a b c e).map Prod.fst = (triplesOf a b c).map tripleKind := by
  unfold ncolsOf triplesOf
  rw [zipQuad_fst a b c a e rfl he]
  simp [List.map_map, Function.comp_def]

theorem kindMask_ncolsOf (K : TripleKind) (a b c e : List Digit) (he : e.length = a.length) :
    kindMask K (ncolsOf a b c e) = kindMask K (ncolsOf a b c a) := by
  rw [kindMask_map, kindMask_map, ncolsOf_fst a b c e he, ncolsOf_fst a b c a rfl]

theorem zipQuad_relabel : ∀ (a b c e : List Digit),
    (zipQuad a b c e).map (fun q => relabel q.1 q.2) =
      relabelWord ((zipQuad a b c e).map Prod.fst) e
  | x :: xs, y :: ys, z :: zs, u :: us => by
    simp only [zipQuad, List.map_cons, relabelWord]
    rw [zipQuad_relabel xs ys zs us]
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | _ :: _, _ :: _, _ :: _, [] => rfl

theorem ncolsOf_snd (a b c e : List Digit) (he : e.length = a.length) :
    (ncolsOf a b c e).map Prod.snd = relabelWord (triplesOf a b c) e := by
  unfold ncolsOf triplesOf
  rw [zipQuad_fst a b c a e rfl he, ← zipQuad_relabel]
  simp [List.map_map, Function.comp_def]

theorem ncolsOf_kinds (a b c e : List Digit) : ∀ q ∈ ncolsOf a b c e, q.1 ∈ allKinds :=
  fun q _ => mem_allKinds q.1

/-- **The product set meets a ball in a tail of a convolution.** -/
theorem count_S_ball (a b c e : List Digit) (hb : b.length = a.length) (hc : c.length = a.length)
    (he : e.length = a.length) (m : TripleKind → ColorCounts) (thr : Nat) :
    count (fun w => inS a b c m w && decide (thr ≤ agreeW e w)) (words a.length) =
      tail thr (convNest (allKinds.map fun K => distL (m K) (wordCounts (esub K (ncolsOf a b c e))))) := by
  have hts := triplesOf_length a b c hb hc
  have hpt : ∀ w ∈ words a.length, (inS a b c m w && decide (thr ≤ agreeW e w)) =
      inProduct allKinds m thr (ncolsOf a b c e) (relabelWord (triplesOf a b c) w) := by
    intro w hw
    have hwl : w.length = a.length := (mem_words_iff_length w _).mp hw
    have hall : (allKinds.all fun K => decide (wordCounts (selectT (kindMask K (ncolsOf a b c e))
        (relabelWord (triplesOf a b c) w)) = m K)) =
        allKinds.all fun K => decide (wordCounts (selectT (kindMask K (ncolsOf a b c a))
          (relabelWord (triplesOf a b c) w)) = m K) :=
      all_congr_mem fun K _ => by rw [kindMask_ncolsOf K a b c e he]
    simp only [inS, inProduct]
    rw [hall, ncolsOf_snd a b c e he,
      agreeW_relabel (triplesOf a b c) e w (by rw [hts, he]) (by rw [hts, hwl])]
  rw [count_congr_mem hpt, ← hts, count_relabel (triplesOf a b c)
    (inProduct allKinds m thr (ncolsOf a b c e)), hts,
    ← ncolsOf_length a b c e hb hc he]
  exact count_inProduct allKinds allKinds_nodup (ncolsOf a b c e) (ncolsOf_kinds a b c e) m thr

/-! ## Agreements with the first three centres -/

/-- `Σ_K (m K)[s K]`: the agreements with a centre whose relabeled symbol on the columns of
type `K` is `s K`, for every word of `S`. -/
def capSum (m : TripleKind → ColorCounts) (s : TripleKind → Digit) : Nat :=
  (allKinds.map fun K => comp (m K) (s K)).sum

theorem agree_centre (a b c x : List Digit) (hb : b.length = a.length) (hc : c.length = a.length)
    (hx : x.length = a.length) (m : TripleKind → ColorCounts) (s : TripleKind → Digit)
    (hs : ∀ q ∈ ncolsOf a b c x, q.2 = s q.1) (w : List Digit) (hw : w ∈ words a.length)
    (hS : inS a b c m w = true) : agreeW x w = capSum m s := by
  have hts := triplesOf_length a b c hb hc
  have hwl : w.length = a.length := (mem_words_iff_length w _).mp hw
  have hrl : (relabelWord (triplesOf a b c) w).length = (ncolsOf a b c x).length := by
    rw [ncolsOf_length a b c x hb hc hx, ← ncolsOf_snd a b c w hwl, List.length_map,
      ncolsOf_length a b c w hb hc hwl]
  rw [agreeW_relabel (triplesOf a b c) x w (by rw [hts, hx]) (by rw [hts, hwl]),
    ← ncolsOf_snd a b c x hx, agree_kinds allKinds allKinds_nodup (ncolsOf a b c x)
      (ncolsOf_kinds a b c x)]
  unfold capSum
  congr 1
  apply map_congr_mem
  intro K _
  have hlen : (selectT (kindMask K (ncolsOf a b c x)) (relabelWord (triplesOf a b c) w)).length =
      (esub K (ncolsOf a b c x)).length := by
    rw [selectT_length _ _ (by rw [kindMask_length]; exact hrl), nTrue_kindMask]
  rw [esub_const K s (ncolsOf a b c x) hs, agreeW_replicate (s K) _ _ hlen,
    kindMask_ncolsOf K a b c x hx]
  have hK := List.all_eq_true.mp hS K (mem_allKinds K)
  rw [decide_eq_true_eq] at hK
  rw [hK]

theorem zipQuad_self_first : ∀ (a b c : List Digit), ∀ q ∈ zipQuad a b c a, q.2 = q.1.1
  | [], _, _, q, hq => by simp [zipQuad] at hq
  | _ :: _, [], _, q, hq => by simp [zipQuad] at hq
  | _ :: _, _ :: _, [], q, hq => by simp [zipQuad] at hq
  | x :: xs, y :: ys, z :: zs, q, hq => by
    simp only [zipQuad, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact zipQuad_self_first xs ys zs q hq

theorem zipQuad_self_second : ∀ (a b c : List Digit), ∀ q ∈ zipQuad a b c b, q.2 = q.1.2.1
  | [], _, _, q, hq => by simp [zipQuad] at hq
  | _ :: _, [], _, q, hq => by simp [zipQuad] at hq
  | _ :: _, _ :: _, [], q, hq => by simp [zipQuad] at hq
  | x :: xs, y :: ys, z :: zs, q, hq => by
    simp only [zipQuad, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact zipQuad_self_second xs ys zs q hq

theorem zipQuad_self_third : ∀ (a b c : List Digit), ∀ q ∈ zipQuad a b c c, q.2 = q.1.2.2
  | [], _, _, q, hq => by simp [zipQuad] at hq
  | _ :: _, [], _, q, hq => by simp [zipQuad] at hq
  | _ :: _, _ :: _, [], q, hq => by simp [zipQuad] at hq
  | x :: xs, y :: ys, z :: zs, q, hq => by
    simp only [zipQuad, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact zipQuad_self_third xs ys zs q hq

theorem ncols_self (a b c x : List Digit) (sel : Triple → Digit) (s : TripleKind → Digit)
    (hsel : ∀ q ∈ zipQuad a b c x, q.2 = sel q.1)
    (hrel : ∀ t : Triple, relabel t (sel t) = s (tripleKind t)) :
    ∀ q ∈ ncolsOf a b c x, q.2 = s q.1 := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  show relabel q'.1 q'.2 = s (tripleKind q'.1)
  rw [hsel q' hq', hrel]

/-- Every word of `S` agrees with the first three centres as prescribed by the
histograms. -/
theorem agree_first_three (a b c : List Digit) (hb : b.length = a.length)
    (hc : c.length = a.length) (m : TripleKind → ColorCounts) (w : List Digit)
    (hw : w ∈ words a.length) (hS : inS a b c m w = true) :
    agreeW a w = capSum m (fun K => (representative K).1) ∧
      agreeW b w = capSum m (fun K => (representative K).2.1) ∧
      agreeW c w = capSum m (fun K => (representative K).2.2) :=
  ⟨agree_centre a b c a hb hc rfl m _ (ncols_self a b c a (·.1) _ (zipQuad_self_first a b c)
      (fun t => (relabel_rep t).1)) w hw hS,
   agree_centre a b c b hb hc hb m _ (ncols_self a b c b (·.2.1) _ (zipQuad_self_second a b c)
      (fun t => (relabel_rep t).2.1)) w hw hS,
   agree_centre a b c c hb hc hc m _ (ncols_self a b c c (·.2.2) _ (zipQuad_self_third a b c)
      (fun t => (relabel_rep t).2.2)) w hw hS⟩

/-! ## Blocking a profile -/

/-- The number of columns of type `K` in a profile. -/
def kindCount (p : TripleMultiplicity) : TripleKind → Nat
  | .aaa => p.1
  | .aab => p.2.1
  | .aba => p.2.2.1
  | .abb => p.2.2.2.1
  | .abc => p.2.2.2.2

theorem esub_length (a b c e : List Digit) (he : e.length = a.length) (K : TripleKind) :
    (esub K (ncolsOf a b c e)).length = kindCount (profileOf a b c) K := by
  rw [esub_length_count, ncolsOf_fst a b c e he]
  cases K <;> rfl

theorem hamming_add_agreeW : ∀ x w : List Digit, x.length = w.length →
    hamming x w + agreeW x w = x.length
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := hamming_add_agreeW xs ys (by simpa using h)
    have hb : bit (decide (x ≠ y)) + bit (decide (x = y)) = 1 := by
      by_cases hxy : x = y <;> simp [hxy, bit]
    show bit (decide (x ≠ y)) + hamming xs ys + (bit (decide (x = y)) + agreeW xs ys) =
      xs.length + 1
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem inHammingBall_iff_agree {n : Nat} (x w : List Digit) (hx : x.length = n)
    (hw : w.length = n) (r : Nat) (hr : r ≤ n) :
    inHammingBall x r w = decide (n - r ≤ agreeW x w) := by
  have h := hamming_add_agreeW x w (hx.trans hw.symm)
  unfold inHammingBall
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- The number of block words of type `K` with symbol counts `m K`; `S` has
`∏ blockCount p m K` words. -/
def blockCount (p : TripleMultiplicity) (m : TripleKind → ColorCounts) (K : TripleKind) : Nat :=
  TernaryMultinomial.multinomial (kindCount p K) (m K).1 (m K).2.1 (m K).2.2

/-- The symbol counts of a further centre on the columns of each type lie in the simplex of
the profile. -/
theorem esub_mem_simplex (a b c x : List Digit) (hx : x.length = a.length) (K : TripleKind) :
    wordCounts (esub K (ncolsOf a b c x)) ∈ simplex (kindCount (profileOf a b c) K) := by
  rw [← esub_length a b c x hx K]
  rcases hwc : wordCounts (esub K (ncolsOf a b c x)) with ⟨u, v, z⟩
  rw [mem_simplex]
  have := wordCounts_total (esub K (ncolsOf a b c x))
  rw [hwc] at this
  exact this

/-- `|S| = ∏ blockCount p m K`. -/
theorem count_inS (a b c : List Digit) (hb : b.length = a.length) (hc : c.length = a.length)
    (m : TripleKind → ColorCounts) :
    count (inS a b c m) (words a.length) = (allKinds.map (blockCount (profileOf a b c) m)).prod := by
  have h0 := count_S_ball a b c a hb hc rfl m 0
  simp only [Nat.zero_le, decide_true, Bool.and_true] at h0
  rw [h0, tail_zero, sum_convNest, List.map_map]
  congr 1
  apply map_congr_mem
  intro K _
  have hK := esub_mem_simplex a b c a rfl K
  rcases hwc : wordCounts (esub K (ncolsOf a b c a)) with ⟨u, v, z⟩
  rw [hwc, mem_simplex] at hK
  simp only [Function.comp_apply, hwc, distL_sum, blockCount]
  rw [hK]

/-- A ball of radius `r` around a further centre `x` meets `S` in a tail of the product of
the block distributions. -/
theorem count_inS_ball {n : Nat} (a b c x : List Digit) (ha : a.length = n)
    (hb : b.length = n) (hc : c.length = n) (hx : x.length = n) (m : TripleKind → ColorCounts)
    (r : Nat) (hr : r ≤ n) :
    count (fun w => inS a b c m w && inHammingBall x r w) (words n) =
      tail (n - r) (convNest (allKinds.map fun K =>
        distL (m K) (wordCounts (esub K (ncolsOf a b c x))))) := by
  have e : ∀ w ∈ words n, (inS a b c m w && inHammingBall x r w) =
      (inS a b c m w && decide (n - r ≤ agreeW x w)) := by
    intro w hw
    rw [inHammingBall_iff_agree x w hx ((mem_words_iff_length w n).mp hw) _ hr]
  rw [count_congr_mem e, ← ha, count_S_ball a b c x (hb.trans ha.symm) (hc.trans ha.symm)
    (hx.trans ha.symm) m]

/-- **Test-set criterion.** Suppose that, whatever the first three centres with profile `p`,
a set of words `S a b c` misses the first three balls, ball `4 + i` meets it in at most
`bound i` words whatever its centre, and `Σ bound i < |S a b c|`. Then `p` is blocked. -/
theorem blocked_of_testSet {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {p : TripleMultiplicity}
    (S : List Digit → List Digit → List Digit → List Digit → Bool) (bound : Nat → Nat)
    (hout : ∀ a b c : List Digit, a.length = n → b.length = n → c.length = n →
      profileOf a b c = p → ∀ w ∈ words n, S a b c w = true →
        agreeW a w ≤ n - L ∧ agreeW b w ≤ n - L + 1 ∧ agreeW c w ≤ n - L + 2)
    (hball : ∀ a b c : List Digit, a.length = n → b.length = n → c.length = n →
      profileOf a b c = p → ∀ x : List Digit, x.length = n → ∀ i, i < L - 3 →
        count (fun w => S a b c w && inHammingBall x (L - 4 - i) w) (words n) ≤ bound i)
    (hsize : ∀ a b c : List Digit, a.length = n → b.length = n → c.length = n →
      profileOf a b c = p → sumTo bound (L - 3) < count (S a b c) (words n)) :
    Blocked n L p := by
  intro a b c ha hb hc hprof rest hrest hlen
  have hball' := hball a b c ha hb hc hprof
  have hsize' := hsize a b c ha hb hc hprof
  have hrestBound : ∀ (cs : List (List Digit)) (i0 : Nat), (∀ x ∈ cs, x.length = n) →
      i0 + cs.length = L - 3 →
      ((ballsAbove 0 cs).map fun f => count (fun w => S a b c w && f w) (words n)).sum ≤
        sumTo (fun j => bound (i0 + j)) cs.length := by
    intro cs
    induction cs with
    | nil => intro _ _ _; simp [ballsAbove, sumTo]
    | cons x xs ih =>
      intro i0 hcs hi0
      simp only [ballsAbove, List.map_cons, List.sum_cons, List.length_cons, Nat.add_zero]
      rw [sumTo_succ_left]
      have h1 := hball' x (hcs x List.mem_cons_self) i0
        (by simp only [List.length_cons] at hi0; omega)
      rw [show L - 4 - i0 = xs.length by simp only [List.length_cons] at hi0; omega] at h1
      have h2 := ih (i0 + 1) (fun z hz => hcs z (List.mem_cons_of_mem _ hz))
        (by simp only [List.length_cons] at hi0; omega)
      have hshift : sumTo (fun j => bound (i0 + 1 + j)) xs.length =
          sumTo (fun j => bound (i0 + (j + 1))) xs.length :=
        sumTo_congr_lt fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j]
      rw [← hshift, Nat.add_zero]
      exact Nat.add_le_add h1 h2
  have htailBound := hrestBound rest 0 hlen (by omega)
  have hdesc : descendingHammingBalls rest = ballsAbove 0 rest := by
    have := descending_append rest []
    simpa [descendingHammingBalls] using this
  -- a word of `S` escapes
  apply exists_false_of_not_all
  intro hall
  have hcover : count (S a b c) (words n) ≤
      count (fun w => S a b c w && over (descendingHammingBalls rest) w) (words n) := by
    apply count_mono
    intro w hw hSw
    have hw' := hall w hw
    obtain ⟨e0, e1, e2⟩ := hout a b c ha hb hc hprof w hw hSw
    have hwl := (mem_words_iff_length w n).mp hw
    have o0 : inHammingBall a (L - 1) w = false := by
      rw [inHammingBall_iff_agree a w ha hwl _ (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    have o1 : inHammingBall b (L - 2) w = false := by
      rw [inHammingBall_iff_agree b w hb hwl _ (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    have o2 : inHammingBall c (L - 3) w = false := by
      rw [inHammingBall_iff_agree c w hc hwl _ (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    rw [descending_three a b c rest L hL hrest] at hw'
    simp only [over, List.any_append, List.any_cons, List.any_nil, o0, o1, o2, Bool.false_or,
      Bool.or_false] at hw'
    simp only [hSw, Bool.true_and]
    exact hw'
  have hunion := count_and_over_le (words n) (S a b c) (descendingHammingBalls rest)
  rw [hdesc] at hcover hunion
  have hsumEq : sumTo (fun j => bound (0 + j)) rest.length = sumTo bound (L - 3) := by
    rw [hrest]
    exact sumTo_congr_lt fun j _ => by rw [Nat.zero_add]
  omega

/-- The words of `S` miss the first three balls when the histograms respect their caps. -/
theorem inS_outside_three {n L : Nat} (a b c : List Digit) (ha : a.length = n)
    (hb : b.length = n) (hc : c.length = n) (m : TripleKind → ColorCounts)
    (hcap0 : capSum m (fun K => (representative K).1) ≤ n - L)
    (hcap1 : capSum m (fun K => (representative K).2.1) ≤ n - L + 1)
    (hcap2 : capSum m (fun K => (representative K).2.2) ≤ n - L + 2)
    (w : List Digit) (hw : w ∈ words n) (hS : inS a b c m w = true) :
    agreeW a w ≤ n - L ∧ agreeW b w ≤ n - L + 1 ∧ agreeW c w ≤ n - L + 2 := by
  obtain ⟨e0, e1, e2⟩ := agree_first_three a b c (hb.trans ha.symm) (hc.trans ha.symm) m w
    (by rw [ha]; exact hw) hS
  exact ⟨e0 ▸ hcap0, e1 ▸ hcap1, e2 ▸ hcap2⟩

/-- **Product test.** Suppose the histograms `m` keep `S` outside the first three balls, and
ball `4 + i` meets `S` in at most `bound i` words whatever its centre. If
`Σ bound i < |S| = ∏ blockCount p m K`, the profile is blocked. -/
theorem blocked_of_product {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {p : TripleMultiplicity}
    (m : TripleKind → ColorCounts) (bound : Nat → Nat)
    (hcap0 : capSum m (fun K => (representative K).1) ≤ n - L)
    (hcap1 : capSum m (fun K => (representative K).2.1) ≤ n - L + 1)
    (hcap2 : capSum m (fun K => (representative K).2.2) ≤ n - L + 2)
    (hdist : ∀ hs : TripleKind → ColorCounts, (∀ K, hs K ∈ simplex (kindCount p K)) →
      ∀ i, i < L - 3 →
        tail (n - L + 4 + i) (convNest (allKinds.map fun K => distL (m K) (hs K))) ≤ bound i)
    (hsum : sumTo bound (L - 3) < (allKinds.map (blockCount p m)).prod) :
    Blocked n L p := by
  refine blocked_of_testSet hL hLn (fun a b c => inS a b c m) bound
    (fun a b c ha hb hc _ => inS_outside_three a b c ha hb hc m hcap0 hcap1 hcap2) ?_ ?_
  · intro a b c ha hb hc hprof x hx i hi
    subst hprof
    rw [count_inS_ball a b c x ha hb hc hx m _ (by omega),
      show n - (L - 4 - i) = n - L + 4 + i by omega]
    exact hdist _ (fun K => esub_mem_simplex a b c x (hx.trans ha.symm) K) i hi
  · intro a b c ha hb hc hprof
    subst hprof
    have h := count_inS a b c (hb.trans ha.symm) (hc.trans ha.symm) m
    rw [ha] at h
    rw [h]
    exact hsum

end ProductHist

#print axioms ProductHist.count_S_ball
#print axioms ProductHist.agree_first_three
#print axioms ProductHist.blocked_of_testSet
#print axioms ProductHist.blocked_of_product
