import Mathproofs.Combinatorics.TernaryProfileBlocked
import Mathproofs.Combinatorics.TernaryBlockDistribution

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
splits off the columns of one type at a time (`count_interleave`, `count_inProduct`).

`blocked_of_product`: if every further ball meets `S` in at most `bound i` words, whatever
the further centre, and `Σ bound i < |S|`, then the profile is blocked.
`TernaryProductCheck` supplies those bounds from kernel-checked packed certificates.
-/

namespace ProductHist
open TernaryCover HammingCover TernaryContingency TernaryNumericRows PackedConv BlockDist
open TwoCentre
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

/-! ## Selecting columns -/

/-- The letters of a word where `mask` is `true`. -/
def selectT : List Bool → List Digit → List Digit
  | true :: ms, d :: ds => d :: selectT ms ds
  | false :: ms, _ :: ds => selectT ms ds
  | _, _ => []

/-- The letters of a word where `mask` is `false`. -/
def selectF : List Bool → List Digit → List Digit
  | true :: ms, _ :: ds => selectF ms ds
  | false :: ms, d :: ds => d :: selectF ms ds
  | _, _ => []

def nTrue : List Bool → Nat
  | [] => 0
  | true :: ms => nTrue ms + 1
  | false :: ms => nTrue ms

def nFalse : List Bool → Nat
  | [] => 0
  | true :: ms => nFalse ms
  | false :: ms => nFalse ms + 1

theorem selectT_length : ∀ (ms : List Bool) (w : List Digit), w.length = ms.length →
    (selectT ms w).length = nTrue ms
  | [], [], _ => rfl
  | true :: ms, _ :: w, h => by
    simp only [selectT, nTrue, List.length_cons]
    rw [selectT_length ms w (by simpa using h)]
  | false :: ms, _ :: w, h => by
    simp only [selectT, nTrue]
    exact selectT_length ms w (by simpa using h)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem weighted_words_succ (f : List Digit → Nat) (n : Nat) :
    weighted f (words (n + 1)) = sum3 (fun d => weighted (fun w => f (d :: w)) (words n)) := by
  simp only [words, weighted_append, weighted_map, sum3, Function.comp_def]

theorem weighted_add {α : Type} (f g : α → Nat) : ∀ L : List α,
    weighted (fun x => f x + g x) L = weighted f L + weighted g L
  | [] => rfl
  | x :: L => by
    simp only [weighted, weighted_add f g L]
    omega

theorem sum3_weighted {α : Type} (f : Digit → α → Nat) (L : List α) :
    sum3 (fun d => weighted (f d) L) = weighted (fun x => sum3 (fun d => f d x)) L := by
  simp only [sum3, weighted_add]

/-- Count words by their letters on two complementary sets of columns. -/
theorem count_interleave : ∀ (ms : List Bool) (R : List Digit → List Digit → Bool),
    count (fun w => R (selectT ms w) (selectF ms w)) (words ms.length) =
      weighted (fun u => count (fun v => R u v) (words (nFalse ms))) (words (nTrue ms))
  | [], R => by simp [words, count, weighted, selectT, selectF, nTrue, nFalse]
  | true :: ms, R => by
    rw [List.length_cons, count_words_succ]
    simp only [selectT, selectF, nTrue, nFalse]
    rw [weighted_words_succ]
    have ih := fun d => count_interleave ms (fun u v => R (d :: u) v)
    simp only [ih]
  | false :: ms, R => by
    rw [List.length_cons, count_words_succ]
    simp only [selectT, selectF, nTrue, nFalse]
    have ih := fun d => count_interleave ms (fun u v => R u (d :: v))
    simp only [ih]
    rw [sum3_weighted]
    apply weighted_congr
    intro u _
    rw [count_words_succ]

/-! ## Columns by type -/

/-- A normalized column: the type of the first three centres' column, and the relabeled
symbol of a further centre. -/
abbrev NCol := TripleKind × Digit

/-- The columns of type `K`. -/
def kindMask (K : TripleKind) : List NCol → List Bool
  | [] => []
  | (k, _) :: cs => decide (k = K) :: kindMask K cs

/-- The further centre's relabeled symbols on the columns of type `K`. -/
def esub (K : TripleKind) : List NCol → List Digit
  | [] => []
  | (k, x) :: cs => if k = K then x :: esub K cs else esub K cs

/-- The columns of the other types. -/
def others (K : TripleKind) : List NCol → List NCol
  | [] => []
  | (k, x) :: cs => if k = K then others K cs else (k, x) :: others K cs

theorem kindMask_eq {K k : TripleKind} (x : Digit) (cs : List NCol) (h : k = K) :
    kindMask K ((k, x) :: cs) = true :: kindMask K cs := by
  simp [kindMask, h]

theorem kindMask_ne {K k : TripleKind} (x : Digit) (cs : List NCol) (h : k ≠ K) :
    kindMask K ((k, x) :: cs) = false :: kindMask K cs := by
  simp [kindMask, h]

theorem esub_eq {K k : TripleKind} (x : Digit) (cs : List NCol) (h : k = K) :
    esub K ((k, x) :: cs) = x :: esub K cs := by
  simp [esub, h]

theorem esub_ne {K k : TripleKind} (x : Digit) (cs : List NCol) (h : k ≠ K) :
    esub K ((k, x) :: cs) = esub K cs := by
  simp [esub, h]

theorem others_eq {K k : TripleKind} (x : Digit) (cs : List NCol) (h : k = K) :
    others K ((k, x) :: cs) = others K cs := by
  simp [others, h]

theorem others_ne {K k : TripleKind} (x : Digit) (cs : List NCol) (h : k ≠ K) :
    others K ((k, x) :: cs) = (k, x) :: others K cs := by
  simp [others, h]

theorem mem_others {K : TripleKind} : ∀ {cols : List NCol} {c : NCol},
    c ∈ others K cols → c ∈ cols ∧ c.1 ≠ K
  | [], _, h => absurd h (by simp [others])
  | (k, x) :: cs, c, h => by
    by_cases hk : k = K
    · rw [others_eq x cs hk] at h
      obtain ⟨h1, h2⟩ := mem_others h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rw [others_ne x cs hk] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, hk⟩
      · obtain ⟨h1, h2⟩ := mem_others h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem selectT_nil (ms : List Bool) : selectT ms [] = [] := by
  cases ms with
  | nil => rfl
  | cons b ms => cases b <;> rfl

theorem selectF_nil (ms : List Bool) : selectF ms [] = [] := by
  cases ms with
  | nil => rfl
  | cons b ms => cases b <;> rfl

theorem kindMask_length (K : TripleKind) : ∀ cols : List NCol,
    (kindMask K cols).length = cols.length
  | [] => rfl
  | (_, _) :: cs => by simp [kindMask, kindMask_length K cs]

theorem nTrue_kindMask (K : TripleKind) : ∀ cols : List NCol,
    nTrue (kindMask K cols) = (esub K cols).length
  | [] => rfl
  | (k, x) :: cs => by
    by_cases h : k = K
    · rw [kindMask_eq x cs h, esub_eq x cs h, nTrue, List.length_cons, nTrue_kindMask K cs]
    · rw [kindMask_ne x cs h, esub_ne x cs h, nTrue, nTrue_kindMask K cs]

theorem nFalse_kindMask (K : TripleKind) : ∀ cols : List NCol,
    nFalse (kindMask K cols) = (others K cols).length
  | [] => rfl
  | (k, x) :: cs => by
    by_cases h : k = K
    · rw [kindMask_eq x cs h, others_eq x cs h, nFalse, nFalse_kindMask K cs]
    · rw [kindMask_ne x cs h, others_ne x cs h, nFalse, List.length_cons, nFalse_kindMask K cs]

theorem select_others {K K' : TripleKind} (hK : K' ≠ K) : ∀ (cols : List NCol) (w : List Digit),
    selectT (kindMask K' (others K cols)) (selectF (kindMask K cols) w) =
      selectT (kindMask K' cols) w
  | [], _ => by simp [kindMask, others, selectT, selectF]
  | (_, _) :: _, [] => by simp only [selectT_nil, selectF_nil]
  | (k, x) :: cs, d :: ds => by
    have ih := select_others hK cs ds
    by_cases h : k = K
    · have h' : k ≠ K' := fun e => hK (e.symm.trans h)
      rw [others_eq x cs h, kindMask_eq x cs h, kindMask_ne x cs h']
      exact ih
    · rw [others_ne x cs h, kindMask_ne x cs h]
      by_cases h' : k = K'
      · rw [kindMask_eq x _ h', kindMask_eq x cs h']
        simp only [selectT, selectF]
        rw [ih]
      · rw [kindMask_ne x _ h', kindMask_ne x cs h']
        exact ih

theorem esub_others {K K' : TripleKind} (hK : K' ≠ K) : ∀ cols : List NCol,
    esub K' (others K cols) = esub K' cols
  | [] => rfl
  | (k, x) :: cs => by
    have ih := esub_others hK cs
    by_cases h : k = K
    · have h' : k ≠ K' := fun e => hK (e.symm.trans h)
      rw [others_eq x cs h, esub_ne x cs h', ih]
    · rw [others_ne x cs h]
      by_cases h' : k = K'
      · rw [esub_eq x _ h', esub_eq x cs h', ih]
      · rw [esub_ne x _ h', esub_ne x cs h', ih]

theorem agree_split (K : TripleKind) : ∀ (cols : List NCol) (w : List Digit),
    agreeW (cols.map Prod.snd) w =
      agreeW (esub K cols) (selectT (kindMask K cols) w) +
        agreeW ((others K cols).map Prod.snd) (selectF (kindMask K cols) w)
  | [], _ => by simp [esub, others, kindMask, agreeW, pairMass, selectT, selectF]
  | (k, x) :: cs, [] => by
    simp only [selectT_nil, selectF_nil, agreeW, pairMass, List.map_cons]
    cases esub K ((k, x) :: cs) <;> cases (others K ((k, x) :: cs)).map Prod.snd <;> rfl
  | (k, x) :: cs, d :: ds => by
    have ih := agree_split K cs ds
    by_cases h : k = K
    · rw [esub_eq x cs h, others_eq x cs h, kindMask_eq x cs h]
      simp only [List.map_cons, selectT, selectF, agreeW, pairMass] at ih ⊢
      omega
    · rw [esub_ne x cs h, others_ne x cs h, kindMask_ne x cs h]
      simp only [List.map_cons, selectT, selectF, agreeW, pairMass] at ih ⊢
      omega

/-! ## Products over the column types -/

/-- Words whose letters on the columns of each type `K ∈ ks` have symbol counts `m K`, and
which agree with the further centre in at least `thr` places. -/
def inProduct (ks : List TripleKind) (m : TripleKind → ColorCounts) (thr : Nat)
    (cols : List NCol) (w : List Digit) : Bool :=
  ks.all (fun K => decide (wordCounts (selectT (kindMask K cols) w) = m K)) &&
    decide (thr ≤ agreeW (cols.map Prod.snd) w)

theorem count_and_const {α : Type} (b : Bool) (P : α → Bool) (L : List α) :
    count (fun x => b && P x) L = bit b * count P L := by
  cases b <;> simp [bit, count_false]

theorem all_congr_mem {α : Type} {f g : α → Bool} :
    ∀ {L : List α}, (∀ x ∈ L, f x = g x) → L.all f = L.all g
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      all_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem map_congr_mem {α β : Type} {f g : α → β} :
    ∀ {L : List α}, (∀ x ∈ L, f x = g x) → L.map f = L.map g
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      map_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem shiftSum_append (g : Nat → Nat) : ∀ (A : List Nat) (x t : Nat),
    shiftSum g (A ++ [x]) t = shiftSum g A t + x * g (t - A.length)
  | [], x, t => by simp [shiftSum]
  | p :: A, x, t => by
    simp only [List.cons_append, shiftSum, shiftSum_append g A x (t - 1), List.length_cons]
    rw [Nat.sub_sub, Nat.add_comm 1 A.length, Nat.add_assoc]

theorem shiftSum_range (g f : Nat → Nat) : ∀ (N t : Nat),
    shiftSum g ((List.range N).map f) t = sumTo (fun k => f k * g (t - k)) N
  | 0, _ => rfl
  | N + 1, t => by
    rw [List.range_succ, List.map_append, List.map_singleton, shiftSum_append,
      shiftSum_range g f N t, sumTo]
    simp

theorem tail_one (thr : Nat) : tail thr [1] = bit (decide (thr ≤ 0)) := by
  cases thr <;> simp [tail, bit]

/-- **Splitting off the column types.** -/
theorem count_inProduct : ∀ (ks : List TripleKind), ks.Nodup → ∀ (cols : List NCol),
    (∀ c ∈ cols, c.1 ∈ ks) → ∀ (m : TripleKind → ColorCounts) (thr : Nat),
    count (inProduct ks m thr cols) (words cols.length) =
      tail thr (convNest (ks.map fun K => distL (m K) (wordCounts (esub K cols))))
  | [], _, [], _, m, thr => by
    simp [inProduct, words, count, convNest, tail_one, agreeW, pairMass]
  | [], _, c :: _, hcols, _, _ => absurd (hcols c List.mem_cons_self) (by simp)
  | K :: ks, hnd, cols, hcols, m, thr => by
    have hK : K ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    have hne : ∀ K' ∈ ks, K' ≠ K := fun K' hK' e => hK (e ▸ hK')
    have hcols' : ∀ c ∈ others K cols, c.1 ∈ ks := by
      intro c hc
      obtain ⟨h1, h2⟩ := mem_others hc
      rcases List.mem_cons.mp (hcols c h1) with h | h
      · exact absurd h h2
      · exact h
    have hsplit : ∀ w ∈ words cols.length, inProduct (K :: ks) m thr cols w =
        (decide (wordCounts (selectT (kindMask K cols) w) = m K) &&
          inProduct ks m (thr - agreeW (esub K cols) (selectT (kindMask K cols) w)) (others K cols)
            (selectF (kindMask K cols) w)) := by
      intro w _
      have hall : (ks.all fun K' => decide (wordCounts (selectT (kindMask K' (others K cols))
          (selectF (kindMask K cols) w)) = m K')) =
          ks.all fun K' => decide (wordCounts (selectT (kindMask K' cols) w) = m K') :=
        all_congr_mem fun K' hK' => by rw [select_others (hne K' hK') cols w]
      have hagree : decide (thr - agreeW (esub K cols) (selectT (kindMask K cols) w) ≤
          agreeW ((others K cols).map Prod.snd) (selectF (kindMask K cols) w)) =
          decide (thr ≤ agreeW (cols.map Prod.snd) w) := by
        rw [agree_split K cols w]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega
      simp only [inProduct, List.all_cons, hall, hagree, Bool.and_assoc]
    rw [count_congr_mem hsplit, ← kindMask_length K cols]
    rw [count_interleave (kindMask K cols) (fun u v => decide (wordCounts u = m K) &&
      inProduct ks m (thr - agreeW (esub K cols) u) (others K cols) v), nTrue_kindMask,
      nFalse_kindMask]
    simp only [count_and_const]
    have ih := fun t => count_inProduct ks hnd' (others K cols) hcols' m t
    simp only [ih]
    rw [map_congr_mem (fun K' hK' => by rw [esub_others (hne K' hK') cols])]
    rw [weighted_regroup (fun u => decide (wordCounts u = m K)) (agreeW (esub K cols))
      (fun k => tail (thr - k) (convNest (ks.map fun K' => distL (m K') (wordCounts (esub K' cols)))))
      ((esub K cols).length + 1) (words (esub K cols).length) (fun u _ => by
        have := agreeW_le (esub K cols) u
        omega)]
    simp only [List.map_cons, convNest]
    rw [tail_conv, distL_wordCounts, shiftSum_range]

/-- Agreements, split by column type. -/
theorem agree_kinds : ∀ (ks : List TripleKind), ks.Nodup → ∀ (cols : List NCol),
    (∀ c ∈ cols, c.1 ∈ ks) → ∀ w : List Digit,
    agreeW (cols.map Prod.snd) w =
      (ks.map fun K => agreeW (esub K cols) (selectT (kindMask K cols) w)).sum
  | [], _, [], _, _ => by simp [agreeW, pairMass]
  | [], _, c :: _, hcols, _ => absurd (hcols c List.mem_cons_self) (by simp)
  | K :: ks, hnd, cols, hcols, w => by
    have hK : K ∉ ks := (List.nodup_cons.mp hnd).1
    have hne : ∀ K' ∈ ks, K' ≠ K := fun K' hK' e => hK (e ▸ hK')
    have hcols' : ∀ c ∈ others K cols, c.1 ∈ ks := by
      intro c hc
      obtain ⟨h1, h2⟩ := mem_others hc
      rcases List.mem_cons.mp (hcols c h1) with h | h
      · exact absurd h h2
      · exact h
    rw [agree_split K cols w, agree_kinds ks (List.nodup_cons.mp hnd).2 (others K cols) hcols'
      (selectF (kindMask K cols) w), List.map_cons, List.sum_cons]
    congr 1
    congr 1
    apply map_congr_mem
    intro K' hK'
    rw [esub_others (hne K' hK'), select_others (hne K' hK')]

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

theorem kindMask_map (K : TripleKind) : ∀ cols : List NCol,
    kindMask K cols = (cols.map Prod.fst).map fun k => decide (k = K)
  | [] => rfl
  | (k, x) :: cs => by simp [kindMask, kindMask_map K cs]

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

/-- The count of symbol `s` in a histogram. -/
def comp (h : ColorCounts) : Digit → Nat
  | .a => h.1
  | .b => h.2.1
  | .c => h.2.2

/-- `Σ_K (m K)[s K]`: the agreements with a centre whose relabeled symbol on the columns of
type `K` is `s K`, for every word of `S`. -/
def capSum (m : TripleKind → ColorCounts) (s : TripleKind → Digit) : Nat :=
  (allKinds.map fun K => comp (m K) (s K)).sum

theorem agreeW_replicate (x : Digit) : ∀ (p : Nat) (u : List Digit), u.length = p →
    agreeW (List.replicate p x) u = comp (wordCounts u) x
  | 0, [], _ => by cases x <;> rfl
  | p + 1, y :: u, h => by
    have ih := agreeW_replicate x p u (by simpa using h)
    cases x <;> cases y <;>
      simp_all [agreeW, pairMass, comp, wordCounts, tally, count, bit, List.replicate_succ] <;> omega
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem esub_const (K : TripleKind) (s : TripleKind → Digit) : ∀ cols : List NCol,
    (∀ q ∈ cols, q.2 = s q.1) → esub K cols = List.replicate (esub K cols).length (s K)
  | [], _ => rfl
  | (k, x) :: cs, h => by
    have ih := esub_const K s cs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have hq : x = s k := h (k, x) List.mem_cons_self
    by_cases hk : k = K
    · rw [esub_eq x cs hk, List.length_cons, List.replicate_succ, ← ih, hq, hk]
    · rw [esub_ne x cs hk]
      exact ih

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

theorem esub_length_count (K : TripleKind) : ∀ cols : List NCol,
    (esub K cols).length = (cols.map Prod.fst).count K
  | [] => rfl
  | (k, x) :: cs => by
    have ih := esub_length_count K cs
    by_cases h : k = K
    · rw [esub_eq x cs h, List.length_cons, ih, List.map_cons, List.count_cons, h]
      simp
    · rw [esub_ne x cs h, ih, List.map_cons, List.count_cons]
      simp [h]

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

theorem count_and_over_le {α : Type} (xs : List α) (P : α → Bool) :
    ∀ fs : List (α → Bool),
      count (fun x => P x && over fs x) xs ≤ (fs.map fun f => count (fun x => P x && f x) xs).sum
  | [] => by
    have e : (fun x => P x && over ([] : List (α → Bool)) x) = fun _ => false := by
      funext x
      simp [over]
    simp [e, count_false]
  | f :: fs => by
    have ih := count_and_over_le xs P fs
    have e : (fun x => P x && over (f :: fs) x) = fun x => (P x && f x) || (P x && over fs x) := by
      funext x
      simp only [over, List.any_cons]
      cases P x <;> simp
    rw [e]
    have hor := count_or_le (fun x => P x && f x) (fun x => P x && over fs x) xs
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The number of block words of type `K` with symbol counts `m K`; `S` has
`∏ blockCount p m K` words. -/
def blockCount (p : TripleMultiplicity) (m : TripleKind → ColorCounts) (K : TripleKind) : Nat :=
  TernaryMultinomial.multinomial (kindCount p K) (m K).1 (m K).2.1 (m K).2.2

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
  intro a b c ha hb hc hprof rest hrest hlen
  subst hprof
  have hb' : b.length = a.length := hb.trans ha.symm
  have hc' : c.length = a.length := hc.trans ha.symm
  -- the histograms of a further centre
  have hhs : ∀ x : List Digit, x.length = n → ∀ K,
      wordCounts (esub K (ncolsOf a b c x)) ∈ simplex (kindCount (profileOf a b c) K) := by
    intro x hx K
    rw [← esub_length a b c x (hx.trans ha.symm) K]
    rcases hwc : wordCounts (esub K (ncolsOf a b c x)) with ⟨u, v, z⟩
    rw [mem_simplex]
    have := wordCounts_total (esub K (ncolsOf a b c x))
    rw [hwc] at this
    exact this
  -- the size of `S`
  have hS : count (inS a b c m) (words n) = (allKinds.map (blockCount (profileOf a b c) m)).prod := by
    have h0 := count_S_ball a b c a hb' hc' rfl m 0
    simp only [Nat.zero_le, decide_true, Bool.and_true] at h0
    rw [ha] at h0
    rw [h0, tail_zero, sum_convNest, List.map_map]
    congr 1
    apply map_congr_mem
    intro K _
    have hK := hhs a ha K
    rcases hwc : wordCounts (esub K (ncolsOf a b c a)) with ⟨u, v, z⟩
    rw [hwc, mem_simplex] at hK
    simp only [Function.comp_apply, hwc, distL_sum, blockCount]
    rw [hK]
  -- each further ball
  have hball : ∀ (x : List Digit), x.length = n → ∀ i, i < L - 3 →
      count (fun w => inS a b c m w && inHammingBall x (L - 4 - i) w) (words n) ≤ bound i := by
    intro x hx i hi
    have e : ∀ w ∈ words n, (inS a b c m w && inHammingBall x (L - 4 - i) w) =
        (inS a b c m w && decide (n - L + 4 + i ≤ agreeW x w)) := by
      intro w hw
      rw [inHammingBall_iff_agree x w hx ((mem_words_iff_length w n).mp hw) _ (by omega),
        show n - (L - 4 - i) = n - L + 4 + i by omega]
    rw [count_congr_mem e, ← ha, count_S_ball a b c x hb' hc' (hx.trans ha.symm) m, ha]
    exact hdist _ (hhs x hx) i hi
  have hrestBound : ∀ (cs : List (List Digit)) (i0 : Nat), (∀ x ∈ cs, x.length = n) →
      i0 + cs.length = L - 3 →
      ((ballsAbove 0 cs).map fun f => count (fun w => inS a b c m w && f w) (words n)).sum ≤
        sumTo (fun j => bound (i0 + j)) cs.length := by
    intro cs
    induction cs with
    | nil => intro _ _ _; simp [ballsAbove, sumTo]
    | cons x xs ih =>
      intro i0 hcs hi0
      simp only [ballsAbove, List.map_cons, List.sum_cons, List.length_cons, Nat.add_zero]
      rw [sumTo_succ_left]
      have h1 := hball x (hcs x List.mem_cons_self) i0 (by simp only [List.length_cons] at hi0; omega)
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
  have hcover : count (inS a b c m) (words n) ≤
      count (fun w => inS a b c m w && over (descendingHammingBalls rest) w) (words n) := by
    apply count_mono
    intro w hw hSw
    have hw' := hall w hw
    have hwa : w ∈ words a.length := by rw [ha]; exact hw
    obtain ⟨e0, e1, e2⟩ := agree_first_three a b c hb' hc' m w hwa hSw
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
  have hunion := count_and_over_le (words n) (inS a b c m) (descendingHammingBalls rest)
  rw [hdesc] at hcover hunion
  have hsumEq : sumTo (fun j => bound (0 + j)) rest.length = sumTo bound (L - 3) := by
    rw [hrest]
    exact sumTo_congr_lt fun j _ => by rw [Nat.zero_add]
  omega

end ProductHist

#print axioms ProductHist.count_S_ball
#print axioms ProductHist.agree_first_three
#print axioms ProductHist.blocked_of_product
