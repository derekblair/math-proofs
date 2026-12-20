import MathProofs.Erdos151.RamseyFarkas

/-! Rows on the numbers of edges between label classes. A configuration
lists its labels, the size of each class and the ordered edge total.
Labels are referred to by their positions, so the coefficients of a row
are comparisons of positions.
The unknowns are the ordered pairs of positions with disjoint labels,
one per pair of classes that can share an edge. Each row follows from
the frozen layer conditions. A tree of cases splits at the alternative
for one double class or at one integer split, and its leaves carry
Farkas certificates. -/
open Finset

namespace Erdos151
open Frozen

/-- A configuration lists its labels without repetitions, the size of
the class of each label and twice the number of edges. -/
structure Config where
  /-- The distinct labels. -/
  labels : List (Finset (Fin 6))
  /-- The size of the class of the label at each position. -/
  sizes : List ℕ
  /-- Twice the number of edges of the residual graph. -/
  total : ℕ
  deriving DecidableEq, Inhabited

/-- The number of labels. -/
def Config.n (cfg : Config) : ℕ := cfg.labels.length

/-- The label at a position. -/
def Config.lab (cfg : Config) (i : Fin cfg.n) : Finset (Fin 6) := cfg.labels.get i

/-- The number of residual vertices in the class of the label at a position. -/
def Config.size (cfg : Config) (i : Fin cfg.n) : ℕ := cfg.sizes.getD i.val 0

/-- The marks of a set of marks, as a bit mask. -/
def Finset.mask (c : Finset (Fin 6)) : ℕ :=
  (if (5 : Fin 6) ∈ c then 32 else 0) + (if (4 : Fin 6) ∈ c then 16 else 0) +
    (if (3 : Fin 6) ∈ c then 8 else 0) + (if (2 : Fin 6) ∈ c then 4 else 0) +
    (if (1 : Fin 6) ∈ c then 2 else 0) + (if (0 : Fin 6) ∈ c then 1 else 0)

/-- The mask is the sum of the powers of two of its marks. -/
theorem Finset.mask_eq_sum (c : Finset (Fin 6)) : Finset.mask c = ∑ a ∈ c, 2 ^ (a : ℕ) := by
  have h : (∑ a ∈ c, 2 ^ (a : ℕ)) = ∑ a : Fin 6, if a ∈ c then 2 ^ (a : ℕ) else 0 := by
    rw [← Finset.sum_filter (fun a => a ∈ c) (fun a => 2 ^ (a : ℕ)), filter_mem_eq_inter, univ_inter]
  rw [h, Fin.sum_univ_six]
  simp only [Finset.mask]
  split_ifs <;> norm_num

/-- The set of marks of a bit mask. -/
def Finset.unmask (b : ℕ) : Finset (Fin 6) :=
  (univ : Finset (Fin 6)).filter fun a => decide (b / 2 ^ (a : ℕ) % 2 = 1)

/-- Every set of marks is the set of its mask. -/
theorem Finset.unmask_mask : ∀ c : Finset (Fin 6), Finset.unmask (Finset.mask c) = c := by
  decide +kernel

/-- Distinct sets of marks have distinct masks. -/
theorem Finset.mask_inj {c d : Finset (Fin 6)} (h : Finset.mask c = Finset.mask d) : c = d := by
  rw [← Finset.unmask_mask c, ← Finset.unmask_mask d, h]

/-- The sizes at the positions whose label has a given mask: the masks
and the sizes are listed in the order of the labels. -/
def Config.sizesOf : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | b :: bs, s :: ss, c => (if b = c then s else 0) + Config.sizesOf bs ss c

/-- The number of residual vertices in the class of a label: the sizes at
the positions whose label has the same mask. -/
def Config.count (cfg : Config) (c : Finset (Fin 6)) : ℕ :=
  Config.sizesOf (cfg.labels.map Finset.mask) cfg.sizes (Finset.mask c)

/-- No label has the mask: no size counts. -/
theorem Config.sizesOf_zero : ∀ (l s : List ℕ) (c : ℕ), (∀ x ∈ l, x ≠ c) →
    Config.sizesOf l s c = 0 := by
  intro l
  induction l with
  | nil => intro s c _; rfl
  | cons x xs ih =>
    intro s c h
    cases s with
    | nil => rfl
    | cons y ys =>
      simp only [Config.sizesOf, ite_eq_right (h x (List.mem_cons_self ..)), zero_add]
      exact ih ys c (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- A positive count comes from a label with the mask. -/
theorem Config.sizesOf_pos : ∀ (l s : List ℕ) (c : ℕ), 0 < Config.sizesOf l s c → ∃ x ∈ l, x = c := by
  intro l
  induction l with
  | nil => intro s c h; simp [Config.sizesOf] at h
  | cons x xs ih =>
    intro s c h
    cases s with
    | nil => simp [Config.sizesOf] at h
    | cons y ys =>
      rw [Config.sizesOf] at h
      by_cases hx : x = c
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · rw [ite_eq_right hx, zero_add] at h
        obtain ⟨z, hz, hzc⟩ := ih ys c h
        exact ⟨z, List.mem_cons_of_mem _ hz, hzc⟩

/-- The sizes of a list without repetitions at the mask of its own
`i`-th entry: the size at `i`. -/
theorem Config.sizesOf_get {l : List ℕ} (hnd : l.Nodup) :
    ∀ (s : List ℕ) (i : ℕ) (hi : i < l.length), Config.sizesOf l s l[i] = s.getD i 0 := by
  induction l with
  | nil =>
    intro s i hi
    simp at hi
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
    intro s i hi
    cases s with
    | nil =>
      cases i <;> rfl
    | cons y ys =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getD_cons_zero, Config.sizesOf]
        rw [Config.sizesOf_zero xs ys x (fun z hz e => h1 (e ▸ hz)), add_zero]
        simp
      | succ i =>
        have hi' : i < xs.length := by simpa [List.length_cons] using hi
        have hxz : x ≠ xs[i] := fun e => h1 (e.symm ▸ List.getElem_mem hi')
        simp only [List.getElem_cons_succ, List.getD_cons_succ, Config.sizesOf, ite_eq_right hxz,
          zero_add]
        exact ih h2 ys i hi'

/-- The multigraph of the double labels of a configuration. -/
def Config.mult (cfg : Config) (a b : Fin 6) : ℕ :=
  if a = b then 0 else cfg.count {a, b}

/-- The degree cap of a label. -/
def capval (c : Finset (Fin 6)) : ℕ := if c = ∅ then 8 else 9 - c.card

/-- Floors proved beyond the table, by independence cap and order. -/
def provedFloor (k n : ℕ) : ℕ :=
  if (k, n) = (6, 20) then 43 else if (k, n) = (7, 26) then 70 else if (k, n) = (7, 27) then 78
  else if (k, n) = (8, 34) then 119 else 0

/-- Lean's least edge count, or none at the cutoff. -/
def least (k n : ℕ) : Option ℕ :=
  if cutoff k ≤ n then none else some (max (edgeFloor k n) (provedFloor k n))

/-- The positions of the labels inside a set of marks. -/
def Config.insideList (cfg : Config) (K : Finset (Fin 6)) : List (Fin cfg.n) :=
  (List.finRange cfg.n).filter fun j => cfg.lab j ⊆ K

/-- The positions of the labels in a row. -/
def Config.rowList (cfg : Config) (a : Fin 6) : List (Fin cfg.n) :=
  (List.finRange cfg.n).filter fun j => a ∈ cfg.lab j

/-- The positions as a finite set, for the sums over classes. -/
def Config.positions (cfg : Config) : Finset (Fin cfg.n) := (List.finRange cfg.n).toFinset

/-- A configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks,
gives a positive size to every class, and has one size for each label. -/
@[reducible] def Config.plain (cfg : Config) : Prop :=
  cfg.labels.Nodup ∧ cfg.labels.length = cfg.sizes.length ∧
    (∀ c ∈ cfg.labels, c = ∅ ∨ (∃ a : Fin 6, c = {a}) ∨ 2 ≤ c.card) ∧
    (∅ ∈ cfg.labels) ∧ (∀ a : Fin 6, {a} ∈ cfg.labels) ∧ ∀ s ∈ cfg.sizes, 0 < s

/-- Every label of a configuration is the label at a position. -/
theorem Config.mem_labels (cfg : Config) {c : Finset (Fin 6)} (h : c ∈ cfg.labels) :
    ∃ k : Fin cfg.n, cfg.lab k = c := by
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp h
  exact ⟨⟨k.val, k.isLt⟩, hk⟩

/-- The label at a position is a label. -/
theorem Config.lab_mem (cfg : Config) (k : Fin cfg.n) : cfg.lab k ∈ cfg.labels :=
  List.getElem_mem k.isLt

/-- A class with a positive size has a position. -/
theorem Config.count_pos (cfg : Config) {c : Finset (Fin 6)} (h : 0 < cfg.count c) :
    ∃ k : Fin cfg.n, cfg.lab k = c := by
  unfold Config.count at h
  obtain ⟨m, hm, hmc⟩ := Config.sizesOf_pos _ _ _ h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
  exact cfg.mem_labels (Finset.mask_inj hmc ▸ hd)

/-- The labels of a configuration without repetitions are distinct at its positions. -/
theorem Config.lab_inj (cfg : Config) (hnd : cfg.labels.Nodup) : Function.Injective cfg.lab := by
  have hget := List.nodup_iff_injective_getElem.mp hnd
  intro i j hij
  have h : (⟨i.val, i.isLt⟩ : Fin cfg.labels.length) = ⟨j.val, j.isLt⟩ :=
    hget (show cfg.labels[i.val] = cfg.labels[j.val] from hij)
  exact Fin.ext (congrArg Fin.val h)

/-- The count of a label is the size at its position. -/
theorem Config.count_eq_size (cfg : Config) (hnd : cfg.labels.Nodup) (k : Fin cfg.n) :
    cfg.count (cfg.lab k) = cfg.size k := by
  unfold Config.count
  have h1 : Finset.mask (cfg.lab k) =
      (cfg.labels.map Finset.mask)[k.val]'(by rw [List.length_map]; exact k.isLt) := by
    rw [List.getElem_map]
    rfl
  rw [h1]
  exact Config.sizesOf_get (hnd.map (fun a b h => Finset.mask_inj h)) cfg.sizes k.val
    (by rw [List.length_map]; exact k.isLt)

/-- The coefficient of the unordered pair of two positions on ordered pairs. -/
def pairCoeff {n : ℕ} (i j : Fin n) (p : Fin n × Fin n) : ℤ :=
  if i = j then (if p = (i, i) then 1 else 0) else (if p = (i, j) ∨ p = (j, i) then 1 else 0)

/-- The kinds of rows. Labels are positions. `T` is the list of positions
with labels inside a set of marks or inside a label, `b` the blank, `j`
and `k` the private groups of a double and `R` the positions of a row. -/
inductive Kind (n : ℕ) where
  | total : Kind n
  | cap (i : Fin n) : Kind n
  | paircap (i j : Fin n) : Kind n
  | floor (K : Finset (Fin 6)) (T : List (Fin n)) : Kind n
  | innerFloor (K : Finset (Fin 6)) (T : List (Fin n)) : Kind n
  | impossibleInnerFloor (K : Finset (Fin 6)) (T : List (Fin n)) : Kind n
  | contact (b i : Fin n) : Kind n
  | pair (i j : Fin n) (d : Option (Fin n)) : Kind n
  | nosilent (b i j k : Fin n) : Kind n
  | sees (i : Fin n) (a : Fin 6) (R : List (Fin n)) : Kind n
  | hit (b i : Fin n) : Kind n
  | silent (b i : Fin n) (T : List (Fin n)) : Kind n
  | impossibleFloor (K : Finset (Fin 6)) (T : List (Fin n)) : Kind n
  | impossibleSilent (b i : Fin n) (T : List (Fin n)) : Kind n
  | le (i j : Fin n) (k : ℕ) : Kind n
  | ge (i j : Fin n) (k : ℕ) : Kind n
  deriving DecidableEq

/-- A row, or its negation. -/
inductive Row (n : ℕ) where
  | pos (k : Kind n) : Row n
  | neg (k : Kind n) : Row n
  deriving DecidableEq

/-- The kind of a row. -/
def Row.kind {n : ℕ} : Row n → Kind n
  | .pos k => k
  | .neg k => k

/-- The base kinds; the others occur on the path of a tree. -/
def Kind.base : Kind n → Bool
  | .total | .cap _ | .paircap _ _ | .floor _ _ | .contact _ _ | .pair _ _ _ | .nosilent _ _ _ _ |
    .sees _ _ _ | .impossibleFloor _ _ | .innerFloor _ _ | .impossibleInnerFloor _ _ => true
  | .hit _ _ | .silent _ _ _ | .impossibleSilent _ _ _ | .le _ _ _ | .ge _ _ _ => false

/-- The well-formedness of a kind: the blank is the blank, the groups are
singletons of two to four vertices, `T` and `R` are the positions they
claim to be, and a `nosilent` double has fourteen vertices with its
groups and the blank. -/
def Kind.ok (cfg : Config) : Kind cfg.n → Bool
  | .total | .cap _ | .paircap _ _ | .le _ _ _ | .ge _ _ _ => true
  | .floor K T =>
      decide (T = cfg.insideList K ∧
        (least (3 + K.card) ((T.map cfg.size).sum + K.card)).isSome = true)
  | .innerFloor K T =>
      decide (T = cfg.insideList K ∧
        (least (min 8 (3 + K.card)) ((T.map cfg.size).sum)).isSome = true)
  | .impossibleInnerFloor K T =>
      decide (T = cfg.insideList K ∧
        (least (min 8 (3 + K.card)) ((T.map cfg.size).sum)).isNone = true)
  | .impossibleFloor K T =>
      decide (T = cfg.insideList K ∧
        (least (3 + K.card) ((T.map cfg.size).sum + K.card)).isNone = true)
  | .contact b i =>
      decide (cfg.lab b = ∅ ∧ (cfg.lab i).card = 1 ∧
        (cfg.size i = 4 ∨ cfg.size i = 3 ∨ cfg.size i = 2))
  | .pair i j d =>
    decide ((cfg.lab i).card = 1 ∧ (cfg.lab j).card = 1 ∧ cfg.lab i ≠ cfg.lab j) &&
      (match d with
       | none => decide (cfg.lab i ∪ cfg.lab j ∉ cfg.labels.toFinset)
       | some k => decide (cfg.lab k = cfg.lab i ∪ cfg.lab j ∧ 0 < cfg.size k))
  | .nosilent b i j k =>
    decide (cfg.lab b = ∅ ∧ cfg.lab i = cfg.lab j ∪ cfg.lab k ∧ (cfg.lab j).card = 1 ∧
      (cfg.lab k).card = 1 ∧ cfg.lab j ≠ cfg.lab k ∧ 14 ≤ cfg.size b + cfg.size j + cfg.size k)
  | .sees i a R => decide (a ∉ cfg.lab i ∧ R = cfg.rowList a)
  | .hit b i => decide (cfg.lab b = ∅ ∧ (cfg.lab i).card = 2)
  | .silent b i T =>
      decide (cfg.lab b = ∅ ∧ (cfg.lab i).card = 2 ∧ T = cfg.insideList (cfg.lab i) ∧
        (least 4 ((T.map cfg.size).sum - 1)).isSome = true)
  | .impossibleSilent b i T =>
      decide (cfg.lab b = ∅ ∧ (cfg.lab i).card = 2 ∧ T = cfg.insideList (cfg.lab i) ∧
        (least 4 ((T.map cfg.size).sum - 1)).isNone = true)

/-- The coefficients of a kind: comparisons of positions. Upper bounds
are negated, so that every row reads as a lower bound. -/
def Kind.coeff : Kind n → Fin n × Fin n → ℤ
  | .total, _p => 1
  | .cap i, p => -((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0))
  | .paircap i j, p => -pairCoeff i j p
  | .floor _K T, p => if T.contains p.1 ∧ T.contains p.2 then 1 else 0
  | .innerFloor _K T, p => if T.contains p.1 ∧ T.contains p.2 then 1 else 0
  | .impossibleInnerFloor _ _, _p => 0
  | .contact b i, p => if p = (b, i) ∨ p = (i, b) then 1 else 0
  | .pair i j _, p => pairCoeff i j p
  | .nosilent b i _ _, p => if p = (b, i) ∨ p = (i, b) then 1 else 0
  | .sees i _a R, p =>
      (if p.1 = i ∧ R.contains p.2 then 1 else 0) + (if p.2 = i ∧ R.contains p.1 then 1 else 0)
  | .hit b i, p => if p = (b, i) ∨ p = (i, b) then 1 else 0
  | .silent _b _i T, p => if T.contains p.1 ∧ T.contains p.2 then 1 else 0
  | .impossibleFloor _ _, _p => 0
  | .impossibleSilent _ _ _, _p => 0
  | .le i j _, p => -pairCoeff i j p
  | .ge i j _, p => pairCoeff i j p

/-- The bounds of a kind. -/
def Kind.bound (cfg : Config) : Kind cfg.n → ℤ
  | .total => cfg.total
  | .cap i => -(2 * (cfg.size i * capval (cfg.lab i)))
  | .paircap i j =>
    if i = j then -(cfg.size i * (cfg.size i - 1)) else -(2 * (cfg.size i * cfg.size j))
  | .floor K T =>
    2 * (((least (3 + K.card) ((T.map cfg.size).sum + K.card)).getD 0 : ℤ) -
      (T.map fun j => (cfg.lab j).card * cfg.size j).sum)
  | .innerFloor K T => 2 * ((least (min 8 (3 + K.card)) ((T.map cfg.size).sum)).getD 0 : ℤ)
  | .impossibleInnerFloor _ _ => 1
  | .impossibleFloor _ _ => 1
  | .impossibleSilent _ _ _ => 1
  | .contact b i =>
    2 * ((if cfg.size i = 4 then 2 * cfg.size b - 4
      else if cfg.size i = 3 then cfg.size b - 2 else cfg.size b - 5 : ℕ) : ℤ)
  | .pair i j d =>
    2 * (((cfg.size i + cfg.size j : ℤ) - 5) + if d.isSome then 1 else 0)
  | .nosilent _b i _ _ => 2 * (cfg.size i : ℤ)
  | .sees i _ _ => 2 * (cfg.size i : ℤ)
  | .hit _b i => 2 * (cfg.size i : ℤ)
  | .silent _b _i T => 2 * ((least 4 ((T.map cfg.size).sum - 1)).getD 0 : ℤ)
  | .le _ _ k => -(2 * (k : ℤ))
  | .ge _ _ k => 2 * ((k : ℤ) + 1)

/-- The row of a kind, in the form `coeff · val ≥ bound`. -/
def Kind.row (cfg : Config) (k : Kind cfg.n) : FRow (Fin cfg.n × Fin cfg.n) :=
  ⟨k.coeff, k.bound cfg⟩

/-- The row of a row, negated for `.neg`. -/
def Row.row (cfg : Config) : Row cfg.n → FRow (Fin cfg.n × Fin cfg.n)
  | .pos k => k.row cfg
  | .neg k => ⟨-k.coeff, -(k.bound cfg)⟩

/-- The unknowns of a configuration: ordered pairs of positions with
disjoint labels, without repetitions. -/
def Config.unknownList (cfg : Config) : List (Fin cfg.n × Fin cfg.n) :=
  (List.finRange cfg.n).flatMap fun i =>
    ((List.finRange cfg.n).filter fun j => Disjoint (cfg.lab i) (cfg.lab j)).map fun j => (i, j)

/-- A tree of cases. -/
inductive Tree (n : ℕ) where
  | leaf : List (Row n × ℤ) → Tree n
  | alt (b i : Fin n) (T : List (Fin n)) (touched quiet : Tree n) : Tree n
  | split (i j : Fin n) (k : ℕ) (below above : Tree n) : Tree n

/-- The rows of one leaf with their multipliers. -/
def Leaf.rows (cfg : Config) (entries : List (Row cfg.n × ℤ)) :
    List (FRow (Fin cfg.n × Fin cfg.n) × ℤ) :=
  entries.map fun e => (e.1.row cfg, e.2)

/-- Only the total row is an equation, so only it is negated. -/
def Row.plain : Row n → Bool
  | .pos _ => true
  | .neg .total => true
  | .neg _ => false

/-- The entries of a leaf are well-formed base rows or rows on its path,
and only the total row is negated. -/
def Leaf.okPart (cfg : Config) (path : List (Row cfg.n)) (entries : List (Row cfg.n × ℤ)) : Bool :=
  entries.all fun e => e.1.plain && e.1.kind.ok cfg && (e.1.kind.base ||
    path.any fun r => r = .pos e.1.kind)

/-- The multipliers give a nonpositive combined coefficient at every
unknown of one chunk. -/
def Leaf.unkPart (cfg : Config) (entries : List (Row cfg.n × ℤ))
    (chunk : List (Fin cfg.n × Fin cfg.n)) : Bool :=
  chunk.all fun p => Farkas.combinedAt p (Leaf.rows cfg entries) ≤ 0

/-- The multipliers are nonnegative and the combined bound is positive. -/
def Leaf.restPart (cfg : Config) (entries : List (Row cfg.n × ℤ)) : Bool :=
  (Leaf.rows cfg entries).all (fun e => 0 ≤ e.2) && decide (0 < Farkas.bounds (Leaf.rows cfg entries))

/-- Check one leaf. Every entry is a well-formed base row or a row on
the path of the leaf, and the multipliers refute the rows. -/
def Leaf.check (cfg : Config) (path : List (Row cfg.n)) (entries : List (Row cfg.n × ℤ)) : Bool :=
  Leaf.okPart cfg path entries && Farkas.check cfg.unknownList (Leaf.rows cfg entries)

theorem List.all_flatMap_id {ι : Type*} (f : ι → Bool) : ∀ l : List (List ι),
    (l.flatMap id).all f = l.all fun c => c.all f
  | [] => rfl
  | c :: l => by simp [List.flatMap, List.all_append]

/-- A leaf is checked piecewise: its entries in groups, the unknowns in
chunks, and the remaining conditions once. -/
theorem Leaf.check_of {cfg : Config} {path : List (Row cfg.n)} {entries ok : List (Row cfg.n × ℤ)}
    {chunks : List (List (Fin cfg.n × Fin cfg.n))} (hok : Leaf.okPart cfg path ok = true)
    (he : ok = entries) (hU : cfg.unknownList = chunks.flatMap id)
    (hc : ∀ c ∈ chunks, Leaf.unkPart cfg entries c = true)
    (hr : Leaf.restPart cfg entries = true) : Leaf.check cfg path entries = true := by
  have hok' : Leaf.okPart cfg path entries = true := he ▸ hok
  have hall : cfg.unknownList.all (fun p => Farkas.combinedAt p (Leaf.rows cfg entries) ≤ 0) = true := by
    rw [hU, List.all_flatMap_id]
    unfold Leaf.unkPart at hc
    rw [List.all_eq_true]
    exact hc
  rw [Leaf.restPart, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨h1, h2⟩ := hr
  have h2' : 0 < Farkas.bounds (Leaf.rows cfg entries) := of_decide_eq_true h2
  rw [Leaf.check, hok', Farkas.check]
  simp only [Bool.true_and, decide_eq_true_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, hall⟩, h2⟩
  rw [List.all_eq_true]
  exact h1

/-- The row of the quiet branch at an alternative: the floor is possible
or the order reaches the cutoff. -/
def Tree.altRow (cfg : Config) (b i : Fin cfg.n) (T : List (Fin cfg.n)) : Kind cfg.n :=
  if (least 4 ((T.map cfg.size).sum - 1)).isSome then .silent b i T else .impossibleSilent b i T

/-- The leaves of a tree with their paths, innermost row first. The quiet
row of an alternative is fixed by the configuration. -/
def Tree.leaves (cfg : Config) (path : List (Row cfg.n)) :
    Tree cfg.n → List (List (Row cfg.n) × List (Row cfg.n × ℤ))
  | .leaf entries => [(path, entries)]
  | .alt b i T touched quiet =>
    touched.leaves cfg (.pos (.hit b i) :: path) ++
      quiet.leaves cfg (.pos (Tree.altRow cfg b i T) :: path)
  | .split i j k below above =>
    below.leaves cfg (.pos (.le i j k) :: path) ++ above.leaves cfg (.pos (.ge i j k) :: path)

/-- Every alternative names the blank and a double of the configuration
together with the positions inside it. -/
def Tree.wellFormed (cfg : Config) : Tree cfg.n → Bool
  | .leaf _ => true
  | .alt b i T touched quiet =>
    decide (cfg.lab b = ∅ ∧ (cfg.lab i).card = 2 ∧ T = cfg.insideList (cfg.lab i)) &&
      touched.wellFormed cfg && quiet.wellFormed cfg
  | .split _ _ _ below above => below.wellFormed cfg && above.wellFormed cfg

end Erdos151
