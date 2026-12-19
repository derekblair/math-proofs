import MathProofs.HasseTreedepth.Matrices
import MathProofs.HasseTreedepth.Queries

/-!
# The instance of Fellows et al. in polynomial time

`fellowsCode x` is the adjacency matrix of the Equitable Coloring instance of Fellows et al.
(`Fellows.eqGraph`) built from the Multicolored Clique instance `x`, its vertices numbered by
their enumeration (`Enumerate.lean`). This file proves that it is built in polynomial time in
every cost model (`pt_fellowsCode`), from the laws alone.

* **Colors.** A color is described by a tuple of five numbers (`ctup`) and numbered by nested
  pairing (`cnum`), injectively.
* **Descriptors.** A vertex is described by six numbers (`fdesc`): a tag for its kind, the two
  ends of its dart, the index of a child, and the numbers of the colors of its list (one color
  for a padding vertex and for a color).
* **Adjacency on descriptors.** `adjF` decides adjacency in `Fellows.eqGraph` from descriptors
  (`adjF_fdesc`): parent pointers of the forest, isolated padding vertices, and a color is adjacent
  to the vertices without it in their list and to the other colors.
* **The descriptor list.** `fellowsL` lists the descriptors of all vertices in the order of the
  enumeration, from the data of `x`: the darts are read off the matrix and the classes, the
  numbers of grandchildren, the targets and the padding are computed on numbers
  (`map_fdesc_toList`).
* `pt_fellowsCode`: the code of `fellowsCode x` is the matrix of `adjF` on `fellowsL`, which the
  closure lemmas build in polynomial time.
-/

namespace HasseTreedepth

namespace Param

open Fellows

/-! ### Colors as numbers -/

/-- `Nat.pair` with a Boolean branch, so that the closure lemmas apply. -/
def pairN (a b : ℕ) : ℕ := bif decide (a < b) then b * b + a else a * a + a + b

theorem pairN_eq (a b : ℕ) : pairN a b = Nat.pair a b := by
  unfold pairN Nat.pair
  by_cases h : a < b <;> simp [h]

theorem pairN_inj {a b c d : ℕ} : pairN a b = pairN c d ↔ a = c ∧ b = d := by
  rw [pairN_eq, pairN_eq, Nat.pair_eq_pair]

/-- A color as a tuple: a tag (`σ`, `ε`, `τ`), three classes and the flag. -/
abbrev CT := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The flag as a number. -/
def bnum (p : Bool) : ℕ := bif p then 1 else 0

theorem bnum_injective : Function.Injective bnum := by
  intro p p' h
  cases p <;> cases p' <;> simp_all [bnum]

/-- The tuple of a color. -/
def ctup {k : ℕ} : Color k → CT
  | .sig a b p => (0, a, b, 0, bnum p)
  | .eps a b p => (1, a, b, 0, bnum p)
  | .tau a b c p => (2, a, b, c, bnum p)

theorem ctup_injective {k : ℕ} : Function.Injective (ctup (k := k)) := by
  intro c c' h
  cases c <;> cases c' <;> simp_all [ctup, Fin.val_inj, bnum_injective.eq_iff]

/-- The number of a color tuple, by nested pairing. -/
def cnumT (t : CT) : ℕ := pairN t.1 (pairN t.2.1 (pairN t.2.2.1 (pairN t.2.2.2.1 t.2.2.2.2)))

theorem cnumT_injective : Function.Injective cnumT := by
  rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
  simp only [cnumT, pairN_inj] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The number of a color. -/
def cnum {k : ℕ} (c : Color k) : ℕ := cnumT (ctup c)

theorem cnum_inj {k : ℕ} {c c' : Color k} : cnum c = cnum c' ↔ c = c' :=
  (cnumT_injective.comp ctup_injective).eq_iff

/-! ### Descriptors and adjacency -/

/-- A descriptor of a vertex of the instance: a tag, the two ends of a dart, the index of a child,
and the numbers of two colors. -/
abbrev FD := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

section Desc

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (col : Fin n → Fin k)

/-- The descriptor of a vertex: a root, a child, a grandchild (with the colors of its list), a
padding vertex for a color, the extra vertex, a color. -/
def fdesc : EVert G col → FD
  | .inl (.inl (.inl d)) =>
    (0, d.1.1, d.1.2, 0, cnum (sigma (grp G col d)), cnum (sigma' (grp G col d)))
  | .inl (.inl (.inr (.inl (d, t)))) =>
    (1, d.1.1, d.1.2, t, cnum (sigma (grp G col d)), cnum (sigma' (grp G col d)))
  | .inl (.inl (.inr (.inr u))) =>
    (2, u.1.1.1, u.1.1.2, 0, cnum (sigma' (grp G col u.1)), cnum (chan G col u))
  | .inl (.inr (.inl q)) => (3, 0, 0, 0, cnum q.1, cnum q.1)
  | .inl (.inr (.inr _)) => (4, 0, 0, 0, 0, 0)
  | .inr c => (5, 0, 0, 0, cnum c, cnum c)

end Desc

/-- **Adjacency on descriptors**: a child and its root, a grandchild and the distinguished child
of its dart, two distinct colors, and a color and a vertex without it in its list. -/
def adjF (a b : FD) : Bool :=
  ((decide (a.1 = 1) && decide (b.1 = 0) || decide (a.1 = 0) && decide (b.1 = 1) ||
      decide (a.1 = 2) && decide (b.1 = 1) && decide (b.2.2.2.1 = 0) ||
      decide (a.1 = 1) && decide (b.1 = 2) && decide (a.2.2.2.1 = 0)) &&
    decide (a.2.1 = b.2.1) && decide (a.2.2.1 = b.2.2.1)) ||
  decide (a.1 = 5) && decide (b.1 = 5) && !decide (a.2.2.2.2.1 = b.2.2.2.2.1) ||
  decide (a.1 = 5) && decide (b.1 < 5) && (decide (b.1 = 4) ||
    !decide (a.2.2.2.2.1 = b.2.2.2.2.1) && !decide (a.2.2.2.2.1 = b.2.2.2.2.2)) ||
  decide (b.1 = 5) && decide (a.1 < 5) && (decide (a.1 = 4) ||
    !decide (b.2.2.2.2.1 = a.2.2.2.2.1) && !decide (b.2.2.2.2.1 = a.2.2.2.2.2))

section Adj

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (col : Fin n → Fin k)

theorem adjF_fdesc (v w : EVert G col) :
    adjF (fdesc G col v) (fdesc G col w) = true ↔ (eqGraph G col).Adj v w := by
  rcases v with ((d | ⟨d, t⟩ | u) | (q | e)) | c <;>
    rcases w with ((d' | ⟨d', t'⟩ | u') | (q' | e')) | c' <;>
    simp [adjF, fdesc, eqGraph, padLists, lists, Selection.lists, forest, Selection.graph,
      Selection.parent, own, cnum_inj, Subtype.ext_iff, Prod.ext_iff, Fin.val_inj] <;>
    simp only [eq_comm, and_comm, and_left_comm, and_assoc]

end Adj

/-! ### The instance on numbers -/

/-- The class of the vertex `u`, from the list of classes. -/
def colN (cols : List ℕ) (u : ℕ) : ℕ := cols.getD u 0

/-- The darts on vertex numbers: ordered pairs of distinct vertices adjacent in the matrix, with
distinct classes. -/
def dartsN (n : ℕ) (rows : List (List Bool)) (cols : List ℕ) : List (ℕ × ℕ) :=
  (List.range n ×ˢ List.range n).filter fun d =>
    !decide (d.1 = d.2) &&
      ((rows.getD d.1 []).getD d.2 false || (rows.getD d.2 []).getD d.1 false) &&
      !decide (colN cols d.1 = colN cols d.2)

/-- `chanColor` on numbers. -/
def chanT (a b c p : ℕ) : CT :=
  bif decide (c = b) then (bif decide (a < b) then (1, a, b, 0, p) else (1, b, a, 0, p))
  else bif decide (b < c) then (2, a, b, c, p) else (2, a, c, b, p)

/-- `sideA` on numbers. -/
def sideN (a b c : ℕ) : ℕ :=
  bif decide (c = b) then (bif decide (a < b) then 1 else 0)
  else bif decide (b < c) then 1 else 0

/-- `ident` on numbers. -/
def identN (n u v cv c : ℕ) : ℕ :=
  bif decide (c = cv) then
    (bif decide (u ≤ v) then u else v) * n + (bif decide (u ≤ v) then v else u)
  else u

/-- `cnt` on numbers. -/
def cntN (n u v cu cv c p : ℕ) : ℕ :=
  bif decide (c = cu) then 0
  else bif decide (sideN cu cv c = p) then n * n - identN n u v cv c else identN n u v cv c

/-- The descriptor of the root of a dart. -/
def rootN (cols : List ℕ) (d : ℕ × ℕ) : FD :=
  (0, d.1, d.2, 0, cnumT (0, colN cols d.1, colN cols d.2, 0, 0),
    cnumT (0, colN cols d.1, colN cols d.2, 0, 1))

/-- The descriptor of a child of the root of a dart. -/
def childN (cols : List ℕ) (q : (ℕ × ℕ) × ℕ) : FD :=
  (1, q.1.1, q.1.2, q.2, cnumT (0, colN cols q.1.1, colN cols q.1.2, 0, 0),
    cnumT (0, colN cols q.1.1, colN cols q.1.2, 0, 1))

/-- The descriptors of the grandchildren of a dart, for every class and flag. -/
def grandsN (n k : ℕ) (cols : List ℕ) (d : ℕ × ℕ) : List FD :=
  (List.range k).flatMap fun c => [0, 1].flatMap fun p =>
    (List.range (cntN n d.1 d.2 (colN cols d.1) (colN cols d.2) c p)).map fun _ =>
      (2, d.1, d.2, 0, cnumT (0, colN cols d.1, colN cols d.2, 0, 1),
        cnumT (chanT (colN cols d.1) (colN cols d.2) c p))

/-- The descriptors of the forest: roots, children, grandchildren. -/
def nvertN (n k : ℕ) (rows : List (List Bool)) (cols : List ℕ) : List FD :=
  (dartsN n rows cols).map (rootN cols) ++
    ((dartsN n rows cols ×ˢ List.range (n ^ 6 + 1)).map (childN cols) ++
      (dartsN n rows cols).flatMap (grandsN n k cols))

/-- The color tuples, in the order of the enumeration of the colors. -/
def colorsN (k : ℕ) : List CT :=
  (List.range k ×ˢ (List.range k ×ˢ [0, 1])).map (fun t => (0, t.1, t.2.1, 0, t.2.2)) ++
    ((List.range k ×ˢ (List.range k ×ˢ [0, 1])).map (fun t => (1, t.1, t.2.1, 0, t.2.2)) ++
      (List.range k ×ˢ (List.range k ×ˢ (List.range k ×ˢ [0, 1]))).map
        fun t => (2, t.1, t.2.1, t.2.2.1, t.2.2.2))

/-- `dartCount` on numbers. -/
def dartCountN (n : ℕ) (rows : List (List Bool)) (cols : List ℕ) (a b : ℕ) : ℕ :=
  ((dartsN n rows cols).filter fun d =>
    decide (colN cols d.1 = a) && decide (colN cols d.2 = b)).length

/-- `target` on color tuples. -/
def targetN (n k : ℕ) (rows : List (List Bool)) (cols : List ℕ) (t : CT) : ℕ :=
  bif decide (t.1 = 0) then
    (bif decide (t.2.1 = t.2.2.1) then 0
    else bif decide (t.2.2.2.2 = 0) then
      (dartCountN n rows cols t.2.1 t.2.2.1 - 1) * (n ^ 6 + 1) + 1
    else (dartCountN n rows cols t.2.1 t.2.2.1 - 1) + (n ^ 6 + 1) +
      (dartCountN n rows cols t.2.1 t.2.2.1 - 1) * ((k - 1) * (n * n)))
  else bif decide (t.1 = 1) then (bif decide (t.2.1 < t.2.2.1) then n * n else 0)
  else bif decide (t.2.2.1 < t.2.2.2.1) && !decide (t.2.1 = t.2.2.1) &&
      !decide (t.2.1 = t.2.2.2.1) then n * n else 0

/-- The descriptors of the padding vertices of the colors. -/
def padN (n k : ℕ) (rows : List (List Bool)) (cols : List ℕ) : List FD :=
  (colorsN k).flatMap fun t =>
    (List.range ((nvertN n k rows cols).length - targetN n k rows cols t)).map fun _ =>
      (3, 0, 0, 0, cnumT t, cnumT t)

/-- `extraCount` on numbers. -/
def extraN (n k : ℕ) (rows : List (List Bool)) (cols : List ℕ) : ℕ :=
  bif decide (((colorsN k).map (targetN n k rows cols)).sum = (nvertN n k rows cols).length) then 0
  else 1

/-- **The descriptor list of the instance** of Fellows et al. for the instance with `n` vertices,
`k` classes, matrix rows `rows` and classes `cols`. -/
def fellowsL (n k : ℕ) (rows : List (List Bool)) (cols : List ℕ) : List FD :=
  (nvertN n k rows cols ++
      (padN n k rows cols ++
        (List.range (extraN n k rows cols)).map fun _ => (4, 0, 0, 0, 0, 0))) ++
    (colorsN k).map fun t => (5, 0, 0, 0, cnumT t, cnumT t)

/-! ### The numbers of an instance -/

/-- The list of classes of an instance, as in its code. -/
def colsOf (x : MCCCode) : List ℕ := (List.finRange x.n).map fun i => (x.col i).val

theorem colN_colsOf (x : MCCCode) (u : Fin x.n) : colN (colsOf x) u = x.col u := by
  simp [colN, colsOf, List.getD_eq_getElem?_getD]

theorem idx_fin {n : ℕ} (u : Fin n) : idx u = u.val := by
  unfold idx
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

theorem toList_bool : FinEnum.toList Bool = [false, true] :=
  FinEnum.toList_ofList _ _ (by decide)

/-- The vertex numbers of a dart. -/
def dnum {n k : ℕ} {G : SimpleGraph (Fin n)} {col : Fin n → Fin k} (d : Dart G col) : ℕ × ℕ :=
  (d.1.1, d.1.2)

theorem map_dnum_toList (x : MCCCode) :
    (FinEnum.toList (Dart x.graph x.col)).map dnum = dartsN x.n (rowsOf x.adj) (colsOf x) := by
  rw [FinEnum.toList_subtype]
  refine (List.map_filterMap_dite _
    (fun d : Fin x.n × Fin x.n => x.graph.Adj d.1 d.2 ∧ x.col d.1 ≠ x.col d.2)
    fun d => ((d.1 : ℕ), (d.2 : ℕ))).trans ?_
  rw [dartsN, ← List.map_coe_finRange_eq_range, List.map_product, List.filter_map,
    FinEnum.toList_prod, FinEnum.toList_fin]
  congr 1
  refine List.filter_congr fun d _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, getD_rowsOf, colN_colsOf]
  simp [MCCCode.graph, Fin.val_inj]

theorem map_ctup_toList (k : ℕ) : (FinEnum.toList (Color k)).map ctup = colorsN k := by
  rw [FinEnum.toList_ofEquiv, List.map_map]
  simp only [colorsN, FinEnum.toList_sum, FinEnum.toList_prod, FinEnum.toList_fin, toList_bool,
    List.map_append, List.map_map, ← List.map_coe_finRange_eq_range, List.map_product,
    show ([0, 1] : List ℕ) = [false, true].map bnum from rfl]
  rfl

theorem ctup_chanColor {k : ℕ} (a b c : Fin k) (p : Bool) :
    ctup (chanColor a b c p) = chanT a b c (bnum p) := by
  unfold chanColor chanT
  by_cases h1 : c = b <;> by_cases h2 : a < b <;> by_cases h3 : b < c <;>
    simp [h1, h2, h3, ctup, Fin.val_inj]

theorem cnum_sig {k : ℕ} (a b : Fin k) (p : Bool) :
    cnum (Color.sig a b p) = cnumT (0, a, b, 0, bnum p) := rfl

theorem cnum_chanColor {k : ℕ} (a b c : Fin k) (p : Bool) :
    cnum (chanColor a b c p) = cnumT (chanT a b c (bnum p)) := by
  rw [cnum, ctup_chanColor]

theorem bnum_true : bnum true = 1 := rfl

theorem bnum_false : bnum false = 0 := rfl

theorem sideN_eq {k : ℕ} (a b c : Fin k) : sideN a b c = bnum (sideA a b c) := by
  unfold sideN sideA
  by_cases h1 : c = b <;> by_cases h2 : a < b <;> by_cases h3 : b < c <;>
    simp [h1, h2, h3, bnum, Fin.val_inj]

theorem ident_eq (x : MCCCode) (d : Dart x.graph x.col) (c : Fin x.k) :
    ident x.graph x.col d c = identN x.n d.1.1 d.1.2 (x.col d.1.2) c := by
  unfold ident identN edgeCode
  simp only [idx_fin, Fintype.card_fin, Fin.val_inj, min_def, max_def]
  by_cases h1 : c = x.col d.1.2 <;> by_cases h2 : (d.1.1 : ℕ) ≤ d.1.2 <;> simp [h1, h2]

theorem cnt_eq (x : MCCCode) (d : Dart x.graph x.col) (c : Fin x.k) (p : Bool) :
    cnt x.graph x.col d c p =
      cntN x.n d.1.1 d.1.2 (x.col d.1.1) (x.col d.1.2) c (bnum p) := by
  unfold cnt cntN
  rw [sideN_eq, ← ident_eq]
  by_cases h1 : c = x.col d.1.1 <;> by_cases h2 : sideA (x.col d.1.1) (x.col d.1.2) c = p <;>
    simp [h1, h2, Z0, Fin.val_inj, bnum_injective.eq_iff]

theorem dartCount_eq (x : MCCCode) (a b : Fin x.k) :
    dartCount x.graph x.col a b = dartCountN x.n (rowsOf x.adj) (colsOf x) a b := by
  unfold dartCount dartCountN
  rw [FinEnum.card_filter_univ, ← map_dnum_toList, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun d _ => ?_
  simp [dnum, colN_colsOf, Fin.val_inj]

theorem target_eq (x : MCCCode) (c : Color x.k) :
    target x.graph x.col c = targetN x.n x.k (rowsOf x.adj) (colsOf x) (ctup c) := by
  rcases c with ⟨a, b, p⟩ | ⟨a, b, p⟩ | ⟨a, b, c, p⟩
  · cases p <;> simp [target, targetN, ctup, bnum, dartCount_eq, Z0, Z1, Fin.val_inj]
  · simp [target, targetN, ctup, Z0]
  · simp [target, targetN, ctup, Z0, Fin.val_inj, and_assoc]

/-! ### The descriptor list -/

theorem grandsN_eq (n k : ℕ) (cols : List ℕ) (dd : ℕ × ℕ) :
    grandsN n k cols dd = (List.finRange k).flatMap fun c : Fin k =>
      (List.range (cntN n dd.1 dd.2 (colN cols dd.1) (colN cols dd.2) c 0)).map (fun _ =>
          (2, dd.1, dd.2, 0, cnumT (0, colN cols dd.1, colN cols dd.2, 0, 1),
            cnumT (chanT (colN cols dd.1) (colN cols dd.2) c 0))) ++
        (List.range (cntN n dd.1 dd.2 (colN cols dd.1) (colN cols dd.2) c 1)).map (fun _ =>
          (2, dd.1, dd.2, 0, cnumT (0, colN cols dd.1, colN cols dd.2, 0, 1),
            cnumT (chanT (colN cols dd.1) (colN cols dd.2) c 1))) := by
  rw [grandsN, ← List.map_coe_finRange_eq_range (n := k), List.flatMap_map]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **The descriptors of the forest**, in the order of the enumeration. -/
theorem map_nvert_toList (x : MCCCode) :
    (FinEnum.toList (NVert x.graph x.col)).map (fun v => fdesc x.graph x.col (.inl (.inl v))) =
      nvertN x.n x.k (rowsOf x.adj) (colsOf x) := by
  have hz : x.n ^ 6 = Z1 (Fin x.n) := by rw [Z1, Fintype.card_fin]
  rw [nvertN, hz, ← map_dnum_toList]
  simp only [FinEnum.toList_sum, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
  · refine List.map_congr_left fun d _ => ?_
    simp [fdesc, rootN, dnum, cnum, ctup, sigma, sigma', grp, colN_colsOf, bnum]
  · rw [FinEnum.toList_prod, FinEnum.toList_fin, ← List.map_coe_finRange_eq_range,
      List.map_product, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp [fdesc, childN, dnum, cnum, ctup, sigma, sigma', grp, colN_colsOf, bnum]
  · rw [List.flatMap_map, FinEnum.toList_sigma, List.map_flatMap]
    refine List.flatMap_congr_fun _ fun d => ?_
    rw [grandsN_eq]
    simp only [FinEnum.toList_sigma, FinEnum.toList_fin, toList_bool, List.map_flatMap,
      List.map_append, List.map_map, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Function.comp_def, fdesc, chan, map_const_finRange, cnt_eq, dnum, colN_colsOf, cnum_sig,
      cnum_chanColor, sigma', grp, bnum_true, bnum_false]

theorem card_nvert (x : MCCCode) :
    Fintype.card (NVert x.graph x.col) = (nvertN x.n x.k (rowsOf x.adj) (colsOf x)).length := by
  rw [← map_nvert_toList, List.length_map, length_toList, FinEnum.card_eq_fintypeCard]

theorem extraCount_eq (x : MCCCode) :
    extraCount (NVert x.graph x.col) (target x.graph x.col) =
      extraN x.n x.k (rowsOf x.adj) (colsOf x) := by
  rw [extraCount, extraN, FinEnum.sum_univ_eq, ← map_ctup_toList, List.map_map, card_nvert]
  have : (target x.graph x.col) = targetN x.n x.k (rowsOf x.adj) (colsOf x) ∘ ctup :=
    funext (target_eq x)
  rw [this]
  by_cases h :
      ((FinEnum.toList (Color x.k)).map (targetN x.n x.k (rowsOf x.adj) (colsOf x) ∘ ctup)).sum =
        (nvertN x.n x.k (rowsOf x.adj) (colsOf x)).length <;>
    simp [h]

/-- **The descriptors of the padding**, in the order of the enumeration. -/
theorem map_pad_toList (x : MCCCode) :
    (FinEnum.toList (PadVert (NVert x.graph x.col) (target x.graph x.col))).map
        (fun v => fdesc x.graph x.col (.inl (.inr v))) =
      padN x.n x.k (rowsOf x.adj) (colsOf x) ++
        (List.range (extraN x.n x.k (rowsOf x.adj) (colsOf x))).map
          fun _ => (4, 0, 0, 0, 0, 0) := by
  rw [FinEnum.toList_sum, List.map_append, List.map_map, List.map_map, FinEnum.toList_fin,
    ← extraCount_eq]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [padN, ← map_ctup_toList, List.flatMap_map, FinEnum.toList_sigma, List.map_flatMap]
    refine List.flatMap_congr_fun _ fun c => ?_
    simp only [FinEnum.toList_fin, List.map_map, Function.comp_def, fdesc, map_const_finRange,
      card_nvert, target_eq, cnum]
  · simp only [Function.comp_def, fdesc, map_const_finRange]

/-- **The descriptors in the order of the enumeration.** -/
theorem map_fdesc_toList (x : MCCCode) :
    (FinEnum.toList (EVert x.graph x.col)).map (fdesc x.graph x.col) =
      fellowsL x.n x.k (rowsOf x.adj) (colsOf x) := by
  unfold instFinEnumEVert
  rw [FinEnum.toList_sum, FinEnum.toList_sum]
  simp only [List.map_append, List.map_map]
  rw [fellowsL]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (map_nvert_toList x) (map_pad_toList x)) ?_
  rw [← map_ctup_toList, List.map_map]
  rfl

/-- **The matrix of the instance through descriptors.** -/
theorem toData_fellowsCode (x : MCCCode) :
    (fellowsCode x).toData = matrixOf (fellowsL x.n x.k (rowsOf x.adj) (colsOf x)) adjF := by
  rw [fellowsCode, GraphCode.toData_ofGraph_eq x.eqG (fdesc x.graph x.col) adjF fun u v => ?_]
  · rw [map_fdesc_toList]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact adjF_fdesc x.graph x.col u v

/-! ### In polynomial time -/

namespace PTS

variable {M : CostModel} {α : Type} [Code α]

theorem pairN' {a b : α → ℕ} (ha : PTS M a) (hb : PTS M b) : PTS M fun x => pairN (a x) (b x) :=
  (ha.pair hb).comp (show PTS M fun q : ℕ × ℕ => pairN q.1 q.2 by unfold pairN; pts)

theorem colN' {cols : α → List ℕ} {u : α → ℕ} (hc : PTS M cols) (hu : PTS M u) :
    PTS M fun x => colN (cols x) (u x) :=
  (hc.pair hu).comp (show PTS M fun q : List ℕ × ℕ => colN q.1 q.2 by unfold colN; pts)

theorem sideN' {a b c : α → ℕ} (ha : PTS M a) (hb : PTS M b) (hc : PTS M c) :
    PTS M fun x => sideN (a x) (b x) (c x) :=
  (ha.pair (hb.pair hc)).comp
    (show PTS M fun q : ℕ × ℕ × ℕ => sideN q.1 q.2.1 q.2.2 by unfold sideN; pts)

theorem chanT' {a b c p : α → ℕ} (ha : PTS M a) (hb : PTS M b) (hc : PTS M c) (hp : PTS M p) :
    PTS M fun x => chanT (a x) (b x) (c x) (p x) :=
  (ha.pair (hb.pair (hc.pair hp))).comp
    (show PTS M fun q : ℕ × ℕ × ℕ × ℕ => chanT q.1 q.2.1 q.2.2.1 q.2.2.2 by unfold chanT; pts)

theorem identN' {n u v cv c : α → ℕ} (hn : PTS M n) (hu : PTS M u) (hv : PTS M v)
    (hcv : PTS M cv) (hc : PTS M c) : PTS M fun x => identN (n x) (u x) (v x) (cv x) (c x) :=
  (hn.pair (hu.pair (hv.pair (hcv.pair hc)))).comp
    (show PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => identN q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 by
      unfold identN; pts)

end PTS

macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.pairN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.colN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.sideN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.chanT')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.identN')

namespace PTS

variable {M : CostModel} {α : Type} [Code α]

theorem cnumT' {t : α → CT} (ht : PTS M t) : PTS M fun x => cnumT (t x) :=
  ht.comp (show PTS M fun t : CT => cnumT t by unfold cnumT; pts)

theorem cntN' {n u v cu cv c p : α → ℕ} (hn : PTS M n) (hu : PTS M u) (hv : PTS M v)
    (hcu : PTS M cu) (hcv : PTS M cv) (hc : PTS M c) (hp : PTS M p) :
    PTS M fun x => cntN (n x) (u x) (v x) (cu x) (cv x) (c x) (p x) :=
  (hn.pair (hu.pair (hv.pair (hcu.pair (hcv.pair (hc.pair hp)))))).comp
    (show PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        cntN q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 by
      unfold cntN; pts)

theorem dartsN' {n : α → ℕ} {rows : α → List (List Bool)} {cols : α → List ℕ} (hn : PTS M n)
    (hrows : PTS M rows) (hcols : PTS M cols) :
    PTS M fun a => dartsN (n a) (rows a) (cols a) :=
  (hn.pair (hrows.pair hcols)).comp
    (show PTS M fun t : ℕ × List (List Bool) × List ℕ => dartsN t.1 t.2.1 t.2.2 by
      unfold dartsN; pts)

theorem colorsN' {k : α → ℕ} (hk : PTS M k) : PTS M fun a => colorsN (k a) :=
  hk.comp (show PTS M fun k : ℕ => colorsN k by unfold colorsN; pts)

end PTS

macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.cnumT')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.cntN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.dartsN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.colorsN')

namespace PTS

variable {M : CostModel} {α : Type} [Code α]

theorem rootN' {cols : α → List ℕ} {d : α → ℕ × ℕ} (hc : PTS M cols) (hd : PTS M d) :
    PTS M fun x => rootN (cols x) (d x) :=
  (hc.pair hd).comp (show PTS M fun q : List ℕ × ℕ × ℕ => rootN q.1 q.2 by unfold rootN; pts)

theorem childN' {cols : α → List ℕ} {q : α → (ℕ × ℕ) × ℕ} (hc : PTS M cols) (hq : PTS M q) :
    PTS M fun x => childN (cols x) (q x) :=
  (hc.pair hq).comp
    (show PTS M fun q : List ℕ × (ℕ × ℕ) × ℕ => childN q.1 q.2 by unfold childN; pts)

theorem grandsN' {n k : α → ℕ} {cols : α → List ℕ} {d : α → ℕ × ℕ} (hn : PTS M n)
    (hk : PTS M k) (hc : PTS M cols) (hd : PTS M d) :
    PTS M fun x => grandsN (n x) (k x) (cols x) (d x) :=
  (hn.pair (hk.pair (hc.pair hd))).comp
    (show PTS M fun q : ℕ × ℕ × List ℕ × ℕ × ℕ => grandsN q.1 q.2.1 q.2.2.1 q.2.2.2 by
      unfold grandsN; pts)

/-- The data of an instance: vertices, classes, rows of the matrix, classes of the vertices. -/
abbrev Data := ℕ × ℕ × List (List Bool) × List ℕ

theorem dartCountN' {n : α → ℕ} {rows : α → List (List Bool)} {cols : α → List ℕ}
    {a b : α → ℕ} (hn : PTS M n) (hrows : PTS M rows) (hcols : PTS M cols) (ha : PTS M a)
    (hb : PTS M b) : PTS M fun x => dartCountN (n x) (rows x) (cols x) (a x) (b x) :=
  (hn.pair (hrows.pair (hcols.pair (ha.pair hb)))).comp
    (show PTS M fun q : ℕ × List (List Bool) × List ℕ × ℕ × ℕ =>
        dartCountN q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 by
      unfold dartCountN; pts)

end PTS

macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.rootN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.childN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.grandsN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.dartCountN')

namespace PTS

variable {M : CostModel} {α : Type} [Code α]

theorem nvertN' {n k : α → ℕ} {rows : α → List (List Bool)} {cols : α → List ℕ} (hn : PTS M n)
    (hk : PTS M k) (hrows : PTS M rows) (hcols : PTS M cols) :
    PTS M fun a => nvertN (n a) (k a) (rows a) (cols a) :=
  (hn.pair (hk.pair (hrows.pair hcols))).comp
    (show PTS M fun t : Data => nvertN t.1 t.2.1 t.2.2.1 t.2.2.2 by unfold nvertN; pts)

theorem targetN' {n k : α → ℕ} {rows : α → List (List Bool)} {cols : α → List ℕ} {t : α → CT}
    (hn : PTS M n) (hk : PTS M k) (hrows : PTS M rows) (hcols : PTS M cols) (ht : PTS M t) :
    PTS M fun a => targetN (n a) (k a) (rows a) (cols a) (t a) :=
  ((hn.pair (hk.pair (hrows.pair hcols))).pair ht).comp
    (show PTS M fun q : Data × CT => targetN q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 by
      unfold targetN; pts)

end PTS

macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.nvertN')
macro_rules | `(tactic| pts_ext) => `(tactic| apply PTS.targetN')

namespace PTS

variable {M : CostModel} {α : Type} [Code α]

theorem fellowsL' {n k : α → ℕ} {rows : α → List (List Bool)} {cols : α → List ℕ}
    (hn : PTS M n) (hk : PTS M k) (hrows : PTS M rows) (hcols : PTS M cols) :
    PTS M fun a => fellowsL (n a) (k a) (rows a) (cols a) :=
  (hn.pair (hk.pair (hrows.pair hcols))).comp
    (show PTS M fun t : Data => fellowsL t.1 t.2.1 t.2.2.1 t.2.2.2 by
      unfold fellowsL padN extraN; pts)

end PTS

variable {M : CostModel}

theorem pt_adjF : PT M fun y : MCCCode × FD × FD => adjF y.2.1 y.2.2 :=
  (show PTS M _ by unfold adjF; pts).1

/-- **The instance of Fellows et al. is built in polynomial time**, in every cost model. -/
theorem pt_fellowsCode : PT M fellowsCode := by
  have hd : PTS M fun x : MCCCode => x.toData := PTS.ident.recode fun _ => rfl
  have hL : PTS M fun x : MCCCode => fellowsL x.n x.k (rowsOf x.adj) (colsOf x) :=
    PTS.fellowsL' hd.fst' hd.snd'.fst' hd.snd'.snd'.fst' hd.snd'.snd'.snd'
  exact (PTS.matrixOf hL pt_adjF).1.recode fun x => congrArg enc (toData_fellowsCode x)

end Param

end HasseTreedepth
