import Mathproofs.Combinatorics.TernaryBlockDistribution

/-!
# Words built from labelled blocks of columns

Label every column of a word with a block label `K : κ`. A *labelled column list* `cols`
records, for each column, its label and the symbol of a further centre `e` on it.

* `kindMask K cols` marks the columns with label `K`; `selectT` and `selectF` cut a word into
  the letters on those columns and the rest (`count_interleave`).
* `inProduct ks m thr cols w`: on the columns of each label `K ∈ ks` the letters of `w` have
  symbol counts `m K`, and `w` agrees with `e` in at least `thr` places. By
  `count_inProduct`, the number of such words is the tail at `thr` of the convolution of the
  block distributions `distL (m K) h_K`, where `h_K` are the symbol counts of `e` on the
  columns of label `K`.
* `agree_kinds` splits an agreement count by label; `agreeW_replicate` and `esub_const`
  evaluate it when `e` is constant on every block.

Nothing here depends on what the labels mean. `TernaryProductHistogram` uses the five column
types of three centres; `TernaryTokushigeProduct` uses the nine types of their differences.
-/

namespace BlockProduct
open TernaryCover HammingCover TernaryContingency TernaryNumericRows PackedConv BlockDist
open ExactPairConvolution (weighted weighted_append weighted_map weighted_congr)

variable {κ : Type} [DecidableEq κ]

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

/-! ## Columns by label

A labelled column `(K, x)` carries its block label `K` and the symbol `x` of a further
centre. -/

/-- The columns with label `K`. -/
def kindMask (K : κ) : List (κ × Digit) → List Bool
  | [] => []
  | (k, _) :: cs => decide (k = K) :: kindMask K cs

/-- The further centre's symbols on the columns with label `K`. -/
def esub (K : κ) : List (κ × Digit) → List Digit
  | [] => []
  | (k, x) :: cs => if k = K then x :: esub K cs else esub K cs

/-- The columns with other labels. -/
def others (K : κ) : List (κ × Digit) → List (κ × Digit)
  | [] => []
  | (k, x) :: cs => if k = K then others K cs else (k, x) :: others K cs

theorem kindMask_eq {K k : κ} (x : Digit) (cs : List (κ × Digit)) (h : k = K) :
    kindMask K ((k, x) :: cs) = true :: kindMask K cs := by
  simp [kindMask, h]

theorem kindMask_ne {K k : κ} (x : Digit) (cs : List (κ × Digit)) (h : k ≠ K) :
    kindMask K ((k, x) :: cs) = false :: kindMask K cs := by
  simp [kindMask, h]

theorem esub_eq {K k : κ} (x : Digit) (cs : List (κ × Digit)) (h : k = K) :
    esub K ((k, x) :: cs) = x :: esub K cs := by
  simp [esub, h]

theorem esub_ne {K k : κ} (x : Digit) (cs : List (κ × Digit)) (h : k ≠ K) :
    esub K ((k, x) :: cs) = esub K cs := by
  simp [esub, h]

theorem others_eq {K k : κ} (x : Digit) (cs : List (κ × Digit)) (h : k = K) :
    others K ((k, x) :: cs) = others K cs := by
  simp [others, h]

theorem others_ne {K k : κ} (x : Digit) (cs : List (κ × Digit)) (h : k ≠ K) :
    others K ((k, x) :: cs) = (k, x) :: others K cs := by
  simp [others, h]

theorem mem_others {K : κ} : ∀ {cols : List (κ × Digit)} {c : (κ × Digit)},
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

theorem kindMask_length (K : κ) : ∀ cols : List (κ × Digit),
    (kindMask K cols).length = cols.length
  | [] => rfl
  | (_, _) :: cs => by simp [kindMask, kindMask_length K cs]

theorem nTrue_kindMask (K : κ) : ∀ cols : List (κ × Digit),
    nTrue (kindMask K cols) = (esub K cols).length
  | [] => rfl
  | (k, x) :: cs => by
    by_cases h : k = K
    · rw [kindMask_eq x cs h, esub_eq x cs h, nTrue, List.length_cons, nTrue_kindMask K cs]
    · rw [kindMask_ne x cs h, esub_ne x cs h, nTrue, nTrue_kindMask K cs]

theorem nFalse_kindMask (K : κ) : ∀ cols : List (κ × Digit),
    nFalse (kindMask K cols) = (others K cols).length
  | [] => rfl
  | (k, x) :: cs => by
    by_cases h : k = K
    · rw [kindMask_eq x cs h, others_eq x cs h, nFalse, nFalse_kindMask K cs]
    · rw [kindMask_ne x cs h, others_ne x cs h, nFalse, List.length_cons, nFalse_kindMask K cs]

theorem select_others {K K' : κ} (hK : K' ≠ K) : ∀ (cols : List (κ × Digit)) (w : List Digit),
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

theorem esub_others {K K' : κ} (hK : K' ≠ K) : ∀ cols : List (κ × Digit),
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

theorem agree_split (K : κ) : ∀ (cols : List (κ × Digit)) (w : List Digit),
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

/-! ## Products over the blocks -/

/-- Words whose letters on the columns of each label `K ∈ ks` have symbol counts `m K`, and
which agree with the further centre in at least `thr` places. -/
def inProduct (ks : List κ) (m : κ → ColorCounts) (thr : Nat)
    (cols : List (κ × Digit)) (w : List Digit) : Bool :=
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

/-- **Splitting off the blocks.** -/
theorem count_inProduct : ∀ (ks : List κ), ks.Nodup → ∀ (cols : List (κ × Digit)),
    (∀ c ∈ cols, c.1 ∈ ks) → ∀ (m : κ → ColorCounts) (thr : Nat),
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

/-- Agreements, split by block. -/
theorem agree_kinds : ∀ (ks : List κ), ks.Nodup → ∀ (cols : List (κ × Digit)),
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

theorem kindMask_map (K : κ) : ∀ cols : List (κ × Digit),
    kindMask K cols = (cols.map Prod.fst).map fun k => decide (k = K)
  | [] => rfl
  | (k, x) :: cs => by simp [kindMask, kindMask_map K cs]

/-- The count of symbol `s` in a histogram. -/
def comp (h : ColorCounts) : Digit → Nat
  | .a => h.1
  | .b => h.2.1
  | .c => h.2.2

theorem agreeW_replicate (x : Digit) : ∀ (p : Nat) (u : List Digit), u.length = p →
    agreeW (List.replicate p x) u = comp (wordCounts u) x
  | 0, [], _ => by cases x <;> rfl
  | p + 1, y :: u, h => by
    have ih := agreeW_replicate x p u (by simpa using h)
    cases x <;> cases y <;>
      simp_all [agreeW, pairMass, comp, wordCounts, tally, count, bit, List.replicate_succ] <;> omega
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem esub_const (K : κ) (s : κ → Digit) : ∀ cols : List (κ × Digit),
    (∀ q ∈ cols, q.2 = s q.1) → esub K cols = List.replicate (esub K cols).length (s K)
  | [], _ => rfl
  | (k, x) :: cs, h => by
    have ih := esub_const K s cs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have hq : x = s k := h (k, x) List.mem_cons_self
    by_cases hk : k = K
    · rw [esub_eq x cs hk, List.length_cons, List.replicate_succ, ← ih, hq, hk]
    · rw [esub_ne x cs hk]
      exact ih

theorem esub_length_count (K : κ) : ∀ cols : List (κ × Digit),
    (esub K cols).length = (cols.map Prod.fst).count K
  | [] => rfl
  | (k, x) :: cs => by
    have ih := esub_length_count K cs
    by_cases h : k = K
    · rw [esub_eq x cs h, List.length_cons, ih, List.map_cons, List.count_cons, h]
      simp
    · rw [esub_ne x cs h, ih, List.map_cons, List.count_cons]
      simp [h]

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

end BlockProduct

#print axioms BlockProduct.count_inProduct
#print axioms BlockProduct.agree_kinds
