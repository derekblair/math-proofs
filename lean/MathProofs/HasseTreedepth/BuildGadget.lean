import MathProofs.HasseTreedepth.Matrices
import MathProofs.HasseTreedepth.Queries

/-!
# The gadget matrix in polynomial time

`gadgetCode g r p` is the order matrix of the gadget poset of the graph `g`, its elements numbered
by their enumeration (`Queries.lean`). This file proves that it is built in polynomial time in
every cost model (`pt_gadgetCode`), from the laws alone.

* **Descriptors.** An element of the gadget is described by five numbers (`GDesc`): a tag for its
  kind, the number of a vertex or the numbers of the two ends of an edge, and two indices
  (`gdesc`). Vertices of the padded graph are numbered `0, …, m + q - 1` (`vnum`).
* **The order on descriptors.** `downD`, `upD` and `locD` compute `down`, `up` and `Loc` from the
  descriptors, so `precD`, which is `upD a ≤ downD b` or `locD a b`, decides the order by the
  explicit form `prec_iff` (`precD_gdesc`).
* **The descriptor list.** `gadgetL` lists the descriptors of all elements in the order of the
  enumeration, from the numbers of vertices `0, …, m + q - 1` and the list of the edges of the
  padded graph, read off the adjacency matrix (`map_gdesc_toList`).
* `pt_gadgetCode`: the code of `gadgetCode g r p` is the matrix of `precD` on `gadgetL`, which the
  closure lemmas build in polynomial time.
-/

universe u v

namespace HasseTreedepth

namespace Param

open Elem

/-! ### Descriptors -/

/-- A descriptor of an element of the gadget: a tag, a vertex or the two ends of an edge, and two
indices. -/
abbrev GDesc := ℕ × ℕ × ℕ × ℕ × ℕ

section Desc

variable {V : Type u} {E : Type v} {r p s : ℕ}

/-- The descriptor of an element, from numbers `vd` of the vertices and pairs of numbers `ed` of
the edges. -/
def gdesc (vd : V → ℕ) (ed : E → ℕ × ℕ) : Elem V E r p s → GDesc
  | anchor i => (0, 0, 0, i, 0)
  | stick j a => (1, 0, 0, j, a)
  | colorLeaf i a => (2, 0, 0, i, a)
  | colorTop i => (3, 0, 0, i, 0)
  | vertexLeaf w a => (4, vd w, 0, 0, a)
  | vertexTop w => (5, vd w, 0, 0, 0)
  | edgeLeaf e a => (6, (ed e).1, (ed e).2, 0, a)
  | edgeTop e => (7, (ed e).1, (ed e).2, 0, 0)
  | lower w i => (8, vd w, 0, i, 0)
  | upper w i => (9, vd w, 0, i, 0)
  | pair e i j => (10, (ed e).1, (ed e).2, i, j)

/-- `down` on descriptors. -/
def downD (r : ℕ) (a : GDesc) : ℕ :=
  bif decide (a.1 = 0) then 2 * a.2.2.2.1
  else bif decide (a.1 = 4) || decide (a.1 = 5) || decide (a.1 = 9) then 2 * r + 1
  else bif decide (a.1 = 6) || decide (a.1 = 7) then 2 * r + 3
  else bif decide (a.1 = 10) then
    (bif decide (a.2.2.2.1 = a.2.2.2.2) then 2 * r + 5 else 2 * r + 3)
  else 2 * a.2.2.2.1 + 1

/-- `up` on descriptors. -/
def upD (r : ℕ) (a : GDesc) : ℕ :=
  bif decide (a.1 = 0) then 2 * a.2.2.2.1 + 1
  else bif decide (a.1 = 4) || decide (a.1 = 5) then 2 * r + 2
  else bif decide (a.1 = 6) || decide (a.1 = 7) then 2 * r + 4
  else bif decide (8 ≤ a.1) then 2 * r + 6
  else 2 * a.2.2.2.1 + 2

/-- `Loc` on descriptors. -/
def locD (a b : GDesc) : Bool :=
  (decide (a.1 = 2) && decide (b.1 = 3) && decide (a.2.2.2.1 = b.2.2.2.1)) ||
  (decide (a.1 = 2) && decide (b.1 = 8) && decide (a.2.2.2.1 = b.2.2.2.1)) ||
  (decide (a.1 = 3) && decide (b.1 = 8) && decide (a.2.2.2.1 = b.2.2.2.1)) ||
  (decide (a.1 = 8) && decide (b.1 = 9) && decide (a.2.1 = b.2.1) &&
    decide (a.2.2.2.1 = b.2.2.2.1)) ||
  ((decide (a.1 = 8) || decide (a.1 = 9)) && decide (b.1 = 10) &&
    ((decide (b.2.1 = a.2.1) && decide (b.2.2.2.1 = a.2.2.2.1)) ||
      (decide (b.2.2.1 = a.2.1) && decide (b.2.2.2.2 = a.2.2.2.1)))) ||
  ((decide (a.1 = 4) && decide (b.1 = 5) || decide (a.1 = 4) && decide (b.1 = 9) ||
      decide (a.1 = 5) && decide (b.1 = 9)) && decide (a.2.1 = b.2.1)) ||
  ((decide (a.1 = 6) && decide (b.1 = 7) || decide (a.1 = 6) && decide (b.1 = 10) ||
      decide (a.1 = 7) && decide (b.1 = 10)) && decide (a.2.1 = b.2.1) &&
    decide (a.2.2.1 = b.2.2.1))

/-- **The order on descriptors**: `up a ≤ down b` or `Loc a b`. -/
def precD (r : ℕ) (a b : GDesc) : Bool := decide (upD r a ≤ downD r b) || locD a b

theorem downD_gdesc (vd : V → ℕ) (ed : E → ℕ × ℕ) (x : Elem V E r p s) :
    downD r (gdesc vd ed x) = down x := by
  cases x <;> simp [downD, gdesc, down, Fin.val_inj]

theorem upD_gdesc (vd : V → ℕ) (ed : E → ℕ × ℕ) (x : Elem V E r p s) :
    upD r (gdesc vd ed x) = up x := by
  cases x <;> simp [upD, gdesc, up]

variable {left right : E → V} {vd : V → ℕ} {ed : E → ℕ × ℕ}

theorem locD_gdesc (hv : Function.Injective vd) (he : Function.Injective ed)
    (hl : ∀ e, (ed e).1 = vd (left e)) (hr : ∀ e, (ed e).2 = vd (right e)) (x y : Elem V E r p s) :
    locD (gdesc vd ed x) (gdesc vd ed y) = true ↔ Loc left right x y := by
  have hE : ∀ e e' : E, (ed e).1 = (ed e').1 ∧ (ed e).2 = (ed e').2 ↔ e = e' := fun e e' =>
    ⟨fun h => he (Prod.ext h.1 h.2), fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  have hL : ∀ e w, (ed e).1 = vd w ↔ left e = w := fun e w => by rw [hl, hv.eq_iff]
  have hR : ∀ e w, (ed e).2 = vd w ↔ right e = w := fun e w => by rw [hr, hv.eq_iff]
  cases x <;> cases y <;> dsimp only [gdesc] <;>
    simp [locD, Loc, hv.eq_iff, Fin.val_inj, hL, hR, hE]

theorem precD_gdesc (hv : Function.Injective vd) (he : Function.Injective ed)
    (hl : ∀ e, (ed e).1 = vd (left e)) (hr : ∀ e, (ed e).2 = vd (right e)) (x y : Elem V E r p s) :
    precD r (gdesc vd ed x) (gdesc vd ed y) = true ↔ prec left right x y := by
  rw [precD, upD_gdesc, downD_gdesc, Bool.or_eq_true, locD_gdesc hv he hl hr, decide_eq_true_iff]
  exact prec_iff.symm

end Desc

/-! ### The descriptor list -/

/-- The descriptors of the gadget, in the order of its enumeration, from the list `VL` of the
numbers of the vertices and the list `EL` of the pairs of numbers of the edges. -/
def gdescL (VL : List ℕ) (EL : List (ℕ × ℕ)) (r p s : ℕ) : List GDesc :=
  (List.range (r + 4)).map (fun i => (0, 0, 0, i, 0)) ++
  (((List.range (r + 2) ×ˢ List.range (p - 1)).map fun x => (1, 0, 0, x.1, x.2)) ++
  (((List.range r ×ˢ List.range (p - s - 1)).map fun x => (2, 0, 0, x.1, x.2)) ++
  ((List.range r).map (fun i => (3, 0, 0, i, 0)) ++
  (((VL ×ˢ List.range (p - 2)).map fun x => (4, x.1, 0, 0, x.2)) ++
  (VL.map (fun w => (5, w, 0, 0, 0)) ++
  (((EL ×ˢ List.range (p - 2)).map fun x => (6, x.1.1, x.1.2, 0, x.2)) ++
  (EL.map (fun e => (7, e.1, e.2, 0, 0)) ++
  (((VL ×ˢ List.range r).map fun x => (8, x.1, 0, x.2, 0)) ++
  (((VL ×ˢ List.range r).map fun x => (9, x.1, 0, x.2, 0)) ++
  ((EL ×ˢ (List.range r ×ˢ List.range r)).map fun x => (10, x.1.1, x.1.2, x.2.1, x.2.2)))))))))))

section Enum

variable {V E : Type} [FinEnum V] [FinEnum E] {r p s : ℕ}

theorem toList_elem :
    FinEnum.toList (Elem V E r p s) = (FinEnum.toList (Model V E r p s)).map ofModel := by
  unfold Elem.instFinEnum
  exact FinEnum.toList_ofEquiv equivModel

/-- **The descriptors in the order of the enumeration.** -/
theorem map_gdesc_toList (vd : V → ℕ) (ed : E → ℕ × ℕ) :
    (FinEnum.toList (Elem V E r p s)).map (gdesc vd ed) =
      gdescL ((FinEnum.toList V).map vd) ((FinEnum.toList E).map ed) r p s := by
  rw [toList_elem, List.map_map]
  simp only [gdescL, FinEnum.toList_sum, FinEnum.toList_prod, FinEnum.toList_fin, List.map_append,
    List.map_map, ← List.map_coe_finRange_eq_range, List.map_product]
  rfl

end Enum

/-! ### The padded graph on vertex numbers -/

/-- The number of a vertex of the padded graph: `a` for the vertex `a` of the graph, `m + b` for
the padding vertex `b`. -/
def vnum (m : ℕ) {q : ℕ} : Fin m ⊕ Fin q → ℕ := Sum.elim Fin.val fun b => m + b.val

theorem vnum_injective (m q : ℕ) : Function.Injective (vnum m (q := q)) := by
  rintro (a | b) (a' | b') h <;> simp only [vnum, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem map_vnum_toList (m q : ℕ) :
    (FinEnum.toList (Fin m ⊕ Fin q)).map (vnum m) = List.range (m + q) := by
  rw [FinEnum.toList_sum, FinEnum.toList_fin, FinEnum.toList_fin, List.map_append, List.map_map,
    List.map_map, List.range_add, ← List.map_coe_finRange_eq_range,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- Adjacency in the padded graph, on vertex numbers, from the number `m` of vertices of the
graph and the rows of its matrix: two distinct vertices of the graph adjacent in the matrix, or
two distinct padding vertices. -/
def padAdjN (m : ℕ) (rows : List (List Bool)) (a b : ℕ) : Bool :=
  bif decide (a < m) && decide (b < m) then
    !decide (a = b) && ((rows.getD a []).getD b false || (rows.getD b []).getD a false)
  else !decide (a < m) && !decide (b < m) && !decide (a = b)

theorem padAdjN_vnum (g : GraphCode) (q : ℕ) (x y : Fin g.m ⊕ Fin q) :
    padAdjN g.m (rowsOf g.adj) (vnum g.m x) (vnum g.m y) = decide (padAdj g.graph q x y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  rcases x with a | b <;> rcases y with a' | b'
  · simp only [padAdjN, vnum, Sum.elim_inl, Fin.is_lt, decide_true, Bool.and_self, Bool.cond_true,
      getD_rowsOf]
    simp [padAdj, GraphCode.graph, Fin.val_inj]
  · simp [padAdjN, vnum, padAdj]
  · simp [padAdjN, vnum, padAdj]
  · simp [padAdjN, vnum, padAdj, Fin.val_inj]

/-- The pair of numbers of the ends of an edge of the padded graph. -/
def edesc (g : GraphCode) (q : ℕ) (e : PadEdge g.graph q) : ℕ × ℕ :=
  (vnum g.m e.1.1, vnum g.m e.1.2)

theorem edesc_injective (g : GraphCode) (q : ℕ) : Function.Injective (edesc g q) := by
  intro e e' h
  simp only [edesc, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (vnum_injective _ _ h.1) (vnum_injective _ _ h.2))

/-- The edges of the padded graph, as pairs of numbers. -/
def edgesN (m : ℕ) (rows : List (List Bool)) (q : ℕ) : List (ℕ × ℕ) :=
  (List.range (m + q) ×ˢ List.range (m + q)).filter fun e => padAdjN m rows e.1 e.2

theorem map_edesc_toList (g : GraphCode) (q : ℕ) :
    (FinEnum.toList (PadEdge g.graph q)).map (edesc g q) = edgesN g.m (rowsOf g.adj) q := by
  rw [FinEnum.toList_subtype]
  refine (List.map_filterMap_dite _ (fun x => padAdj g.graph q x.1 x.2)
    fun x : (Fin g.m ⊕ Fin q) × (Fin g.m ⊕ Fin q) => (vnum g.m x.1, vnum g.m x.2)).trans ?_
  rw [edgesN, ← map_vnum_toList, List.map_product, List.filter_map, FinEnum.toList_prod]
  congr 1
  refine List.filter_congr fun x _ => ?_
  exact (padAdjN_vnum g q x.1 x.2).symm

/-! ### The gadget matrix -/

/-- **The descriptor list of the gadget** of the graph with `m` vertices and matrix rows `rows`,
for `r` colors and the prime `p`. -/
def gadgetL (m : ℕ) (rows : List (List Bool)) (r p : ℕ) : List GDesc :=
  gdescL (List.range (m + padCount m r)) (edgesN m rows (padCount m r)) r p (padClass m r)

/-- **The gadget matrix through descriptors.** -/
theorem toData_gadgetCode (g : GraphCode) (r p : ℕ) :
    (gadgetCode g r p).toData = matrixOf (gadgetL g.m (rowsOf g.adj) r p) (precD r) := by
  rw [gadgetCode, PosetCode.toData_ofEnum_eq _ (gdesc (vnum g.m) (edesc g _)) (precD r)
    fun u v => ?_]
  · rw [map_gdesc_toList, map_vnum_toList, map_edesc_toList, gadgetL, Fintype.card_fin]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact precD_gdesc (vnum_injective _ _) (edesc_injective _ _) (fun _ => rfl) (fun _ => rfl) u v

/-! ### In polynomial time -/

namespace PTS

variable {M : CostModel} {α : Type} [Code α]

theorem gdescL' {VL : α → List ℕ} {EL : α → List (ℕ × ℕ)} {r p s : α → ℕ} (hV : PTS M VL)
    (hE : PTS M EL) (hr : PTS M r) (hp : PTS M p) (hs : PTS M s) :
    PTS M fun a => gdescL (VL a) (EL a) (r a) (p a) (s a) :=
  (hV.pair (hE.pair (hr.pair (hp.pair hs)))).comp
    (show PTS M fun t : List ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ =>
        gdescL t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 by unfold gdescL; pts)

theorem edgesN' {m : α → ℕ} {rows : α → List (List Bool)} {q : α → ℕ} (hm : PTS M m)
    (hrows : PTS M rows) (hq : PTS M q) : PTS M fun a => edgesN (m a) (rows a) (q a) :=
  (hm.pair (hrows.pair hq)).comp
    (show PTS M fun t : ℕ × List (List Bool) × ℕ => edgesN t.1 t.2.1 t.2.2 by
      unfold edgesN padAdjN; pts)

theorem gadgetL' {m : α → ℕ} {rows : α → List (List Bool)} {r p : α → ℕ} (hm : PTS M m)
    (hrows : PTS M rows) (hr : PTS M r) (hp : PTS M p) :
    PTS M fun a => gadgetL (m a) (rows a) (r a) (p a) := by
  have hq : PTS M fun a => padCount (m a) (r a) := by
    unfold padCount
    exact sub hr (mod hm hr) |>.mod hr
  exact gdescL' (range' (add hm hq)) (edgesN' hm hrows hq) hr hp
    (by unfold padClass; exact (add hm hq).div hr)

end PTS

variable {M : CostModel}

theorem pt_precD : PT M fun y : (GraphCode × ℕ × ℕ) × GDesc × GDesc => precD y.1.2.1 y.2.1 y.2.2 :=
  (show PTS M _ by unfold precD upD downD locD; pts).1

/-- **The gadget matrix is built in polynomial time**, in every cost model. -/
theorem pt_gadgetCode : PT M fun x : GraphCode × ℕ × ℕ => gadgetCode x.1 x.2.1 x.2.2 := by
  have hd : PTS M fun x : GraphCode × ℕ × ℕ => x.1.toData :=
    PTS.fst.comp (PTS.ident.recode fun _ => rfl)
  have hL : PTS M fun x : GraphCode × ℕ × ℕ => gadgetL x.1.m (rowsOf x.1.adj) x.2.1 x.2.2 :=
    PTS.gadgetL' hd.fst' hd.snd' PTS.snd.fst' PTS.snd.snd'
  exact (PTS.matrixOf hL pt_precD).1.recode fun x =>
    congrArg enc (toData_gadgetCode x.1 x.2.1 x.2.2)

end Param

end HasseTreedepth
