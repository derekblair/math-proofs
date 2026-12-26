import Mathlib

namespace ModularJumpExchange

variable {T : Type*}

/-- Total score of adjacent pairs, with no contribution from an empty or
singleton list. No symmetry assumption is imposed on the score. -/
def adjacency (score : T → T → ℕ) : List T → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: zs => score a b + adjacency score (b :: zs)

/-- The score across one block boundary. -/
def cut (score : T → T → ℕ) (xs ys : List T) : ℕ :=
  match xs.getLast?, ys.head? with
  | some a, some b => score a b
  | _, _ => 0

theorem adjacency_append (score : T → T → ℕ) (xs ys : List T) :
    adjacency score (xs ++ ys) =
      adjacency score xs + adjacency score ys + cut score xs ys := by
  induction xs with
  | nil => simp [adjacency, cut]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [adjacency, cut]
      | cons b ys =>
        simp only [List.cons_append, List.nil_append, adjacency, cut, List.getLast?_singleton,
          List.head?_cons, zero_add]
        omega
    | cons b zs =>
      simp only [List.cons_append, adjacency] at ih ⊢
      have hcut : cut score (a :: b :: zs) ys = cut score (b :: zs) ys := by
        simp [cut]
      rw [hcut]
      omega

theorem cut_append_left (score : T → T → ℕ) (xs ys zs : List T) (hy : ys ≠ []) :
    cut score (xs ++ ys) zs = cut score ys zs := by
  simp [cut, List.getLast?_append_of_ne_nil _ hy]

/-- Exact five-block score formula. The prefix and suffix may be empty. -/
theorem adjacency_fiveBlocks (score : T → T → ℕ) (U A X B V : List T)
    (hA : A ≠ []) (hX : X ≠ []) (hB : B ≠ []) :
    adjacency score ((((U ++ A) ++ X) ++ B) ++ V) =
      adjacency score U + adjacency score A + adjacency score X + adjacency score B +
        adjacency score V + cut score U A + cut score A X + cut score X B + cut score B V := by
  rw [adjacency_append, cut_append_left score _ _ _ hB]
  rw [adjacency_append score ((U ++ A) ++ X) B, cut_append_left score _ _ _ hX]
  rw [adjacency_append score (U ++ A) X, cut_append_left score _ _ _ hA, adjacency_append score U A]
  omega

/-- Moving B across X changes only the three exposed boundaries. In
particular the score cannot decrease if the three removed cuts were zero. -/
theorem adjacency_exchange (score : T → T → ℕ) (U A X B V : List T)
    (hA : A ≠ []) (hX : X ≠ []) (hB : B ≠ [])
    (hAX : cut score A X = 0) (hXB : cut score X B = 0) (hBV : cut score B V = 0) :
    adjacency score ((((U ++ A) ++ B) ++ X) ++ V) =
      adjacency score ((((U ++ A) ++ X) ++ B) ++ V) +
        cut score A B + cut score B X + cut score X V := by
  rw [adjacency_fiveBlocks score U A B X V hA hB hX,
      adjacency_fiveBlocks score U A X B V hA hX hB, hAX, hXB, hBV]
  omega

/-- Moving B left over X changes the relative order only between those two
blocks; all other order constraints are inherited. -/
theorem pairwise_exchange (R : T → T → Prop) (U X B V : List T)
    (h : (U ++ (X ++ B) ++ V).Pairwise R)
    (cross : ∀ b ∈ B, ∀ x ∈ X, R b x) :
    (U ++ (B ++ X) ++ V).Pairwise R := by
  simp only [List.pairwise_append, List.mem_append] at h ⊢
  aesop

/-- Zero boundary score from zero score on every eligible pair of letters. -/
theorem cut_eq_zero (score : T → T → ℕ) (xs ys : List T)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, score a b = 0) : cut score xs ys = 0 := by
  unfold cut
  split
  · rename_i a b ha hb
    exact h a (List.mem_of_getLast? ha) b (List.mem_of_head? hb)
  · rfl

/-- The endpoints of nonempty blocks realize any constant cross-score. -/
theorem cut_eq_constant (score : T → T → ℕ) (xs ys : List T)
    (hx : xs ≠ []) (hy : ys ≠ []) (n : ℕ)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, score a b = n) : cut score xs ys = n := by
  unfold cut
  rw [List.getLast?_eq_getLast_of_ne_nil hx, List.head?_eq_some_head hy]
  exact h _ (List.getLast_mem hx) _ (List.head_mem hy)

theorem adjacency_unit_le_length (score : T → T → ℕ)
    (unit : ∀ a b, score a b ≤ 1) (w : List T) :
    adjacency score w ≤ w.length := by
  induction w with
  | nil => simp [adjacency]
  | cons a tail ih =>
    cases tail with
    | nil => simp [adjacency]
    | cons b tail =>
      simp only [adjacency, List.length_cons] at ih ⊢
      have hs := unit a b
      omega

section Quotient

variable [PartialOrder T]

/-- Orders among all occurrences of distinct comparable types are respected. -/
def Valid (w : List T) : Prop := w.Pairwise (fun a b => ¬ b < a)

def Incomparable (a b : T) : Prop := ¬ a ≤ b ∧ ¬ b ≤ a

/-- Because B is a middle i-run, the first letter after it is incomparable
to i: an i occurs before that letter and another i occurs later. -/
theorem trailing_first_incomp (U A X B V : List T) (i : T)
    (hB : B ≠ []) (Bi : ∀ b ∈ B, b = i)
    (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V))
    (later : i ∈ V) (front : V.head? ≠ some i)
    (v : T) (hv : V.head? = some v) : Incomparable i v := by
  cases V with
  | nil => simp at hv
  | cons y V =>
    have hy : y = v := Option.some.inj hv
    subst v
    have hne : i ≠ y := by
      intro h
      apply front
      simpa using h.symm
    have htail : i ∈ V := by
      simpa [hne] using later
    have hw := List.pairwise_append.mp valid
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil B hB
    have hnot₁ : ¬ y < i := by
      have hnot := hw.2.2 b (List.mem_append_right _ hb) y (by simp)
      rwa [Bi b hb] at hnot
    have hnot₂ : ¬ i < y := (List.pairwise_cons.mp hw.2.1).1 i htail
    exact ⟨fun le => hnot₂ (lt_of_le_of_ne le hne),
      fun le => hnot₁ (lt_of_le_of_ne le (Ne.symm hne))⟩

/-- Between consecutive runs of i, every crossed letter is automatically
incomparable to i: one i precedes it and another follows it in a valid word. -/
theorem between_runs_incomp (U A X B V : List T) (i : T)
    (hA : A ≠ []) (hB : B ≠ [])
    (Ai : ∀ a ∈ A, a = i) (Bi : ∀ b ∈ B, b = i)
    (noI : i ∉ X) (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V)) :
    ∀ x ∈ X, Incomparable i x := by
  intro x hx
  have hne : i ≠ x := fun e => noI (e.symm ▸ hx)
  have hbeforeB := (List.pairwise_append.mp valid).1
  have hpartsB := List.pairwise_append.mp hbeforeB
  have hpartsX := List.pairwise_append.mp hpartsB.1
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A hA
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil B hB
  have hn₁ : ¬ i < x := by
    have h := hpartsB.2.2 x (List.mem_append_right _ hx) b hb
    rwa [Bi b hb] at h
  have hn₂ : ¬ x < i := by
    have h := hpartsX.2.2 a (List.mem_append_right _ ha) x hx
    rwa [Ai a ha] at h
  exact ⟨fun h => hn₁ (lt_of_le_of_ne h hne), fun h => hn₂ (lt_of_le_of_ne h (Ne.symm hne))⟩

/-- Crossing two incomparable blocks preserves quotient validity. -/
theorem valid_middleExchange (U A X B V : List T) (i : T)
    (Bi : ∀ b ∈ B, b = i) (cross : ∀ x ∈ X, Incomparable i x)
    (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V)) :
    Valid ((((U ++ A) ++ B) ++ X) ++ V) := by
  unfold Valid at valid ⊢
  have hs : ∀ b ∈ B, ∀ x ∈ X, ¬ x < b := by
    intro b hb x hx
    rw [Bi b hb]
    exact fun lt => (cross x hx).2 (le_of_lt lt)
  simpa [List.append_assoc] using pairwise_exchange (fun a b : T => ¬ b < a)
    (U ++ A) X B V (by simpa [List.append_assoc] using valid) hs

/-- Strict-comparability bump score of a quotient boundary. -/
def strictScore [DecidableLT T] (a b : T) : ℕ := if a < b then 1 else 0

/-- The real strict bump gain is exactly the one newly exposed cross-type
boundary. Concatenated same-type blocks contribute no strict bump. -/
theorem strict_bump_exchange [DecidableLT T] (U A X B V : List T) (i : T)
    (hA : A ≠ []) (hX : X ≠ []) (hB : B ≠ [])
    (Ai : ∀ a ∈ A, a = i) (Bi : ∀ b ∈ B, b = i)
    (cross : ∀ x ∈ X, Incomparable i x)
    (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V))
    (later : i ∈ V) (front : V.head? ≠ some i) :
    adjacency strictScore ((((U ++ A) ++ B) ++ X) ++ V) =
      adjacency strictScore ((((U ++ A) ++ X) ++ B) ++ V) + cut strictScore X V := by
  have hAX : cut strictScore A X = 0 := cut_eq_zero _ _ _ (fun a ha x hx => by
    rw [Ai a ha]
    have hn : ¬ i < x := fun h => (cross x hx).1 (le_of_lt h)
    simp [strictScore, hn])
  have hXB : cut strictScore X B = 0 := cut_eq_zero _ _ _ (fun x hx b hb => by
    rw [Bi b hb]
    have hn : ¬ x < i := fun h => (cross x hx).2 (le_of_lt h)
    simp [strictScore, hn])
  have hBX : cut strictScore B X = 0 := cut_eq_zero _ _ _ (fun b hb x hx => by
    rw [Bi b hb]
    have hn : ¬ i < x := fun h => (cross x hx).1 (le_of_lt h)
    simp [strictScore, hn])
  have hAB : cut strictScore A B = 0 := cut_eq_zero _ _ _ (fun a ha b hb => by
    rw [Ai a ha, Bi b hb]
    simp [strictScore])
  have hBV : cut strictScore B V = 0 := by
    unfold cut
    split
    · rename_i b v hb hv
      have hi := trailing_first_incomp U A X B V i hB Bi valid later front v hv
      rw [Bi b (List.mem_of_getLast? hb)]
      have hn : ¬ i < v := fun h => hi.1 (le_of_lt h)
      simp [strictScore, hn]
    · rfl
  rw [adjacency_exchange strictScore U A X B V hA hX hB hAX hXB hBV, hAB, hBX]
  simp

/-- Number of same-type links. These are combinatorial links, not strict
quotient bumps; they control the well-founded run simplification. -/
def sameScore [DecidableEq T] (a b : T) : ℕ := if a = b then 1 else 0

theorem sameScore_eq_zero [DecidableEq T] {i x : T} (h : Incomparable i x) :
    sameScore i x = 0 ∧ sameScore x i = 0 := by
  have hv : i ≠ x := fun eq => h.1 (le_of_eq eq)
  simp [sameScore,hv,Ne.symm hv]

/-- A score supported on equal types cannot decrease in the exchange.
Keeping the score variable lets us track each type's runs separately. -/
theorem equality_supported_exchange (score : T → T → ℕ)
    (off : ∀ a b, a ≠ b → score a b = 0) (U A X B V : List T) (i : T)
    (hA : A ≠ []) (hX : X ≠ []) (hB : B ≠ [])
    (Ai : ∀ a ∈ A, a = i) (Bi : ∀ b ∈ B, b = i)
    (cross : ∀ x ∈ X, Incomparable i x)
    (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V))
    (later : i ∈ V) (front : V.head? ≠ some i) :
    adjacency score ((((U ++ A) ++ B) ++ X) ++ V) =
      adjacency score ((((U ++ A) ++ X) ++ B) ++ V) + score i i + cut score X V := by
  have hAX : cut score A X = 0 := cut_eq_zero _ _ _ (fun a ha x hx => by
    rw [Ai a ha]
    exact off _ _ (fun eq => (cross x hx).1 (le_of_eq eq)))
  have hXB : cut score X B = 0 := cut_eq_zero _ _ _ (fun x hx b hb => by
    rw [Bi b hb]
    exact off _ _ (fun eq => (cross x hx).2 (le_of_eq eq)))
  have hBX : cut score B X = 0 := cut_eq_zero _ _ _ (fun b hb x hx => by
    rw [Bi b hb]
    exact off _ _ (fun eq => (cross x hx).1 (le_of_eq eq)))
  have hAB : cut score A B = score i i := cut_eq_constant _ _ _ hA hB (score i i) (fun a ha b hb => by
    rw [Ai a ha, Bi b hb])
  have hBV : cut score B V = 0 := by
    unfold cut
    split
    · rename_i b v hb hv
      have hi := trailing_first_incomp U A X B V i hB Bi valid later front v hv
      rw [Bi b (List.mem_of_getLast? hb)]
      exact off _ _ (fun eq => hi.1 (le_of_eq eq))
    · rfl
  rw [adjacency_exchange score U A X B V hA hX hB hAX hXB hBV, hAB, hBX, add_zero]

theorem same_link_exchange [DecidableEq T] (U A X B V : List T) (i : T)
    (hA : A ≠ []) (hX : X ≠ []) (hB : B ≠ [])
    (Ai : ∀ a ∈ A, a = i) (Bi : ∀ b ∈ B, b = i)
    (cross : ∀ x ∈ X, Incomparable i x)
    (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V))
    (later : i ∈ V) (front : V.head? ≠ some i) :
    adjacency sameScore ((((U ++ A) ++ B) ++ X) ++ V) =
      adjacency sameScore ((((U ++ A) ++ X) ++ B) ++ V) + 1 + cut sameScore X V := by
  have hoff : ∀ a b : T, a ≠ b → sameScore a b = 0 := by
    intro a b hne
    simp [sameScore,hne]
  have hh := equality_supported_exchange sameScore hoff U A X B V i
    hA hX hB Ai Bi cross valid later front
  have he : sameScore i i = 1 := by simp [sameScore]
  rwa [he] at hh

/-- The run count for one specified type cannot increase in the exchange. -/
def typeScore [DecidableEq T] (t a b : T) : ℕ := if a = t ∧ b = t then 1 else 0

def typeRunMeasure [DecidableEq T] (t : T) (w : List T) : ℕ :=
  w.count t - adjacency (typeScore t) w

theorem typeRunMeasure_exchange_le [DecidableEq T] (U A X B V : List T) (i t : T)
    (hA : A ≠ []) (hX : X ≠ []) (hB : B ≠ [])
    (Ai : ∀ a ∈ A, a = i) (Bi : ∀ b ∈ B, b = i)
    (cross : ∀ x ∈ X, Incomparable i x)
    (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V))
    (later : i ∈ V) (front : V.head? ≠ some i) :
    typeRunMeasure t ((((U ++ A) ++ B) ++ X) ++ V) ≤
      typeRunMeasure t ((((U ++ A) ++ X) ++ B) ++ V) := by
  have hoff : ∀ a b : T, a ≠ b → typeScore t a b = 0 := by
    intro a b hne
    have hn : ¬ (a=t ∧ b=t) := fun ⟨ha,hb⟩ => hne (ha.trans hb.symm)
    simp [typeScore,hn]
  have hh := equality_supported_exchange (typeScore t) hoff U A X B V i
    hA hX hB Ai Bi cross valid later front
  have hc : ((((U ++ A) ++ B) ++ X) ++ V).count t =
      ((((U ++ A) ++ X) ++ B) ++ V).count t := by
    simp only [List.count_append]
    omega
  unfold typeRunMeasure
  omega

/-- Difference between length and same-type links, i.e. the total number
of runs (zero for the empty word). -/
def runMeasure [DecidableEq T] (w : List T) : ℕ := w.length-adjacency sameScore w

/-- Count maximal equal-type runs by marking the last letter of each run. -/
def runs [DecidableEq T] : List T → ℕ
  | [] => 0
  | [_] => 1
  | a::b::zs => (if a = b then 0 else 1) + runs (b::zs)

omit [PartialOrder T] in
theorem runs_add_links [DecidableEq T] (w : List T) :
    runs w + adjacency sameScore w = w.length := by
  induction w with
  | nil => simp [runs, adjacency]
  | cons a tail ih =>
    cases tail with
    | nil => simp [runs, adjacency]
    | cons b tail =>
      by_cases hh : a=b
      · simp only [runs, adjacency, sameScore, hh, ite_true, List.length_cons] at ih ⊢
        omega
      · simp only [runs, adjacency, sameScore, hh, ite_false, List.length_cons] at ih ⊢
        omega

omit [PartialOrder T] in
theorem runMeasure_eq_runs [DecidableEq T] (w : List T) : runMeasure w = runs w := by
  unfold runMeasure
  have h := runs_add_links w
  omega

theorem runMeasure_exchange_lt [DecidableEq T] (U A X B V : List T) (i : T)
    (hA : A ≠ []) (hX : X ≠ []) (hB : B ≠ [])
    (Ai : ∀ a ∈ A, a = i) (Bi : ∀ b ∈ B, b = i)
    (cross : ∀ x ∈ X, Incomparable i x)
    (valid : Valid ((((U ++ A) ++ X) ++ B) ++ V))
    (later : i ∈ V) (front : V.head? ≠ some i) :
    runMeasure ((((U ++ A) ++ B) ++ X) ++ V) <
      runMeasure ((((U ++ A) ++ X) ++ B) ++ V) := by
  have he := same_link_exchange U A X B V i hA hX hB Ai Bi cross valid later front
  have hu : ∀ a b : T, sameScore a b ≤ 1 := by
    intro a b
    by_cases h : a=b <;> simp [sameScore,h]
  have hle := adjacency_unit_le_length sameScore hu ((((U ++ A) ++ B) ++ X) ++ V)
  have hlen : ((((U ++ A) ++ B) ++ X) ++ V).length =
      ((((U ++ A) ++ X) ++ B) ++ V).length := by simp only [List.length_append]; omega
  unfold runMeasure
  omega

end Quotient

section Cuts

variable {E : Type*} [DecidableEq E]

/-- No choice of c cuts can retain more than the original b bumps, or more
than the number of adjacency positions remaining after the cuts. -/
theorem retained_upper (sites bumps cuts : Finset E) (hb : bumps ⊆ sites)
    (hc : cuts ⊆ sites) :
    (bumps \ cuts).card ≤ min bumps.card (sites.card-cuts.card) := by
  apply le_min
  · exact Finset.card_le_card Finset.sdiff_subset
  · rw [← Finset.card_sdiff_of_subset hc]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left cuts hb)

/-- The upper bound is attained by spending cuts on nonbumps first. -/
theorem retained_optimal (sites bumps : Finset E) (hb : bumps ⊆ sites)
    (c : ℕ) (hc : c ≤ sites.card) :
    ∃ cuts ⊆ sites, cuts.card = c ∧
      (bumps \ cuts).card = min bumps.card (sites.card-c) := by
  let others := sites \ bumps
  have hsum := Finset.card_sdiff_add_card_eq_card hb
  change others.card + bumps.card = sites.card at hsum
  by_cases hn : c ≤ others.card
  · obtain ⟨cuts,hs,he⟩ := Finset.exists_subset_card_eq hn
    have hdisj : Disjoint bumps cuts := Finset.disjoint_sdiff.mono_right hs
    have hd : bumps \ cuts = bumps := by
      ext x
      constructor
      · exact fun h => (Finset.mem_sdiff.mp h).1
      · intro hx
        exact Finset.mem_sdiff.mpr ⟨hx, fun hx' => Finset.disjoint_left.mp hdisj hx hx'⟩
    refine ⟨cuts,hs.trans Finset.sdiff_subset,he,?_⟩
    rw [hd, min_eq_left]
    omega
  · have hmore : c-others.card ≤ bumps.card := by omega
    obtain ⟨extra,he,hec⟩ := Finset.exists_subset_card_eq hmore
    have hdisj : Disjoint others extra :=
      Finset.disjoint_sdiff.symm.mono_right he
    have hd : bumps \ (others ∪ extra) = bumps \ extra := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      constructor
      · tauto
      · intro hx
        exact ⟨hx.1, ⟨fun ht => (Finset.mem_sdiff.mp ht).2 hx.1,hx.2⟩⟩
    refine ⟨others ∪ extra,Finset.union_subset Finset.sdiff_subset (he.trans hb),?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hec]
      omega
    · rw [hd, Finset.card_sdiff_of_subset he, hec, min_eq_right (by omega)]
      omega

/-- A single split in a child word of length m preserves exactly
min(b,m−2) bumps in the optimal cut placement. -/
theorem one_split_optimal (sites bumps : Finset E) (hb : bumps ⊆ sites)
    (m : ℕ) (hm : 2 ≤ m) (hcard : sites.card = m-1) :
    ∃ cuts ⊆ sites, cuts.card = 1 ∧
      (bumps \ cuts).card = min bumps.card (m-2) := by
  obtain ⟨cuts,hs,hsize,hval⟩ := retained_optimal sites bumps hb 1 (by omega)
  exact ⟨cuts,hs,hsize, by rw [hval,hcard]; congr 1⟩

end Cuts

#print axioms adjacency_append
#print axioms adjacency_fiveBlocks
#print axioms adjacency_exchange
#print axioms pairwise_exchange
#print axioms cut_eq_zero
#print axioms trailing_first_incomp
#print axioms between_runs_incomp
#print axioms valid_middleExchange
#print axioms strict_bump_exchange
#print axioms equality_supported_exchange
#print axioms same_link_exchange
#print axioms typeRunMeasure_exchange_le
#print axioms runMeasure_eq_runs
#print axioms runMeasure_exchange_lt
#print axioms retained_upper
#print axioms retained_optimal
#print axioms one_split_optimal

end ModularJumpExchange
