import MathProofs.HasseTreedepth.Problems
import MathProofs.HasseTreedepth.Programs
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.GetD

/-!
# Matrices of enumerated relations, built in polynomial time

`GraphCode.ofGraph` and `PosetCode.ofEnum` number the elements of a type by its explicit
enumeration (`FinEnum`) and write a relation as a Boolean matrix. This file reduces building such
a matrix to two computations on concrete data, each in polynomial time by the laws of the cost
model:

* a list of *descriptors*, values with a code that stand for the elements, in the order of the
  enumeration;
* the relation, as a Boolean function of two descriptors.

* `FinEnum.toList_sum`, `toList_prod`, `toList_fin`, `toList_sigma`, `toList_subtype`,
  `toList_ofEquiv`: the enumerations of Mathlib list the elements of sums, products, sigma types
  and subtypes in a fixed order, which the descriptor lists follow.
* `matrixOf L rel`: the length of `L` and the rows of `rel` on `L`; `GraphCode.toData_ofGraph_eq`
  and `PosetCode.toData_ofEnum_eq` identify the code of an enumerated matrix with it.
* `PTS.matrixOf`: the matrix of a relation that runs in polynomial time on a list built in
  polynomial time is built in polynomial time.
-/

universe u v

namespace HasseTreedepth

/-! ### Enumerations and lists

These lemmas about Mathlib's `FinEnum` and `List` are kept in the namespace `HasseTreedepth`, so
that they add no names to Mathlib's namespaces. -/

namespace FinEnum

variable {α : Type u}

theorem toList_ofNodupList [DecidableEq α] (xs : List α) (h : ∀ x, x ∈ xs) (hn : xs.Nodup) :
    @FinEnum.toList α (FinEnum.ofNodupList xs h hn) = xs :=
  List.map_get_finRange xs

theorem toList_ofList [DecidableEq α] (xs : List α) (h : ∀ x, x ∈ xs) (hn : xs.Nodup) :
    @FinEnum.toList α (FinEnum.ofList xs h) = xs := by
  unfold FinEnum.ofList
  rw [toList_ofNodupList, hn.dedup]

theorem toList_fin (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n :=
  toList_ofList _ _ (List.nodup_finRange n)

theorem toList_sum {β : Type v} [FinEnum α] [FinEnum β] :
    FinEnum.toList (α ⊕ β) = (FinEnum.toList α).map Sum.inl ++ (FinEnum.toList β).map Sum.inr := by
  refine toList_ofList _ _ ((FinEnum.nodup_toList.map Sum.inl_injective).append
    (FinEnum.nodup_toList.map Sum.inr_injective) ?_)
  simp [List.disjoint_left]

theorem toList_prod {β : Type v} [FinEnum α] [FinEnum β] :
    FinEnum.toList (α × β) = FinEnum.toList α ×ˢ FinEnum.toList β :=
  toList_ofList _ _ (FinEnum.nodup_toList.product FinEnum.nodup_toList)

theorem toList_sigma {β : α → Type v} [FinEnum α] [∀ a, FinEnum (β a)] :
    FinEnum.toList (Sigma β) =
      (FinEnum.toList α).flatMap fun a => (FinEnum.toList (β a)).map (Sigma.mk a) :=
  toList_ofList _ _ (FinEnum.nodup_toList.sigma fun _ => FinEnum.nodup_toList)

theorem toList_subtype [FinEnum α] (p : α → Prop) [DecidablePred p] :
    FinEnum.toList {x // p x} =
      (FinEnum.toList α).filterMap fun x => if h : p x then some ⟨x, h⟩ else none := by
  refine toList_ofList _ _ (FinEnum.nodup_toList.filterMap fun a a' b ha ha' => ?_)
  by_cases h : p a <;> by_cases h' : p a' <;> simp_all [Subtype.ext_iff]

theorem toList_ofEquiv {β : Type v} [FinEnum α] (h : β ≃ α) :
    @FinEnum.toList β (FinEnum.ofEquiv α h) = (FinEnum.toList α).map h.symm := by
  simp only [FinEnum.toList, List.map_map]
  rfl

/-- A sum over a type, along its enumeration. -/
theorem sum_univ_eq {β : Type v} [FinEnum α] [Fintype α] [AddCommMonoid β] (f : α → β) :
    ∑ a, f a = ((FinEnum.toList α).map f).sum := by
  rw [← List.sum_toFinset f FinEnum.nodup_toList]
  congr 1
  ext a
  simp [FinEnum.mem_toList]

/-- The number of elements of a type with a property, along its enumeration. -/
theorem card_filter_univ [FinEnum α] [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ((FinEnum.toList α).filter fun a => decide (P a)).length := by
  rw [← List.toFinset_card_of_nodup (FinEnum.nodup_toList.filter _)]
  congr 1
  ext a
  simp [FinEnum.mem_toList]

end FinEnum

namespace List

variable {α β γ δ ε : Type*}

/-- Mapping a product of lists through maps of its factors. -/
theorem map_product_map (l₁ : List α) (l₂ : List β) (f : α → γ) (g : β → δ) (h : γ × δ → ε) :
    (l₁ ×ˢ l₂).map (fun q => h (f q.1, g q.2)) = ((l₁.map f) ×ˢ (l₂.map g)).map h := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.product_cons, List.map_append, List.map_map, List.map_cons, ih]
    rfl

/-- The values of the elements of a subtype listed by `filterMap`. -/
theorem map_filterMap_dite (l : List α) (p : α → Prop) [DecidablePred p] (f : α → β) :
    (l.filterMap fun x => if h : p x then some (⟨x, h⟩ : {x // p x}) else none).map
        (fun y => f y.1) = (l.filter fun x => decide (p x)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

/-- A product of mapped lists. -/
theorem map_product (l₁ : List α) (l₂ : List β) (f : α → γ) (g : β → δ) :
    l₁.map f ×ˢ l₂.map g = (l₁ ×ˢ l₂).map (Prod.map f g) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.product_cons, List.map_append, List.map_map, ih]
    rfl

/-- `flatMap` with pointwise equal functions. -/
theorem flatMap_congr_fun {f g : α → List β} (l : List α) (h : ∀ a, f a = g a) :
    l.flatMap f = l.flatMap g := by
  rw [funext h]

/-- A product of lists as a concatenation. -/
theorem product_eq_flatMap (l₁ : List α) (l₂ : List β) :
    l₁ ×ˢ l₂ = l₁.flatMap fun a => l₂.map fun b => (a, b) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [List.product_cons, List.flatMap_cons, ih]

end List

namespace Param

/-! ### Matrices on descriptor lists -/

/-- The matrix of `rel` on the list `L`: the length of `L` and the rows `rel a b` for `a`, `b` in
`L`. -/
def matrixOf {D : Type} (L : List D) (rel : D → D → Bool) : ℕ × List (List Bool) :=
  (L.length, L.map fun a => L.map fun b => rel a b)

/-- The entry `(i, j)` of a matrix, read from its rows. -/
theorem getD_rowsOf {N : ℕ} (f : Fin N → Fin N → Bool) (i j : Fin N) :
    ((rowsOf f).getD i []).getD j false = f i j := by
  simp [rowsOf, List.getD_eq_getElem?_getD]

/-- The rows of a matrix whose entries are a function of the indices, over `List.range N`. -/
theorem rowsOf_eq_range {N : ℕ} (f : Fin N → Fin N → Bool) (F : ℕ → ℕ → Bool)
    (h : ∀ i j : Fin N, f i j = F i j) :
    rowsOf f = (List.range N).map fun a => (List.range N).map (F a) := by
  rw [rowsOf, ← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.map_map]
  exact List.map_congr_left fun j _ => h i j

/-- A constant map over `List.finRange m` as one over `List.range m`. -/
theorem map_const_finRange {β : Type*} (m : ℕ) (y : β) :
    (List.finRange m).map (fun _ => y) = (List.range m).map fun _ => y := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem rowsOf_enum {X : Type} [FinEnum X] (R : X → X → Bool) :
    rowsOf (fun i j : Fin (FinEnum.card X) => R (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)) =
      (FinEnum.toList X).map fun u => (FinEnum.toList X).map fun v => R u v := by
  simp only [rowsOf, FinEnum.toList, List.map_map]
  rfl

theorem length_toList (X : Type) [FinEnum X] : (FinEnum.toList X).length = FinEnum.card X := by
  rw [FinEnum.toList, List.length_map, List.length_finRange]

/-- The rows of an enumerated relation, through descriptors. -/
theorem rowsOf_enum_desc {X D : Type} [FinEnum X] (R : X → X → Bool) (desc : X → D)
    (rel : D → D → Bool) (h : ∀ u v, rel (desc u) (desc v) = R u v) :
    matrixOf ((FinEnum.toList X).map desc) rel =
      (FinEnum.card X, rowsOf fun i j : Fin (FinEnum.card X) =>
        R (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)) := by
  rw [rowsOf_enum, matrixOf, List.length_map, length_toList]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => List.map_congr_left fun v _ => ?_
  exact h u v

/-- **The code of an enumerated graph**, through descriptors of its vertices. -/
theorem GraphCode.toData_ofGraph_eq {X D : Type} [FinEnum X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (desc : X → D) (rel : D → D → Bool)
    (h : ∀ u v, rel (desc u) (desc v) = decide (G.Adj u v)) :
    (GraphCode.ofGraph G).toData = matrixOf ((FinEnum.toList X).map desc) rel :=
  (rowsOf_enum_desc (fun u v => decide (G.Adj u v)) desc rel h).symm

/-- **The code of an enumerated relation**, through descriptors of its elements. -/
theorem PosetCode.toData_ofEnum_eq {X D : Type} [FinEnum X] (lt : X → X → Prop)
    [DecidableRel lt] (desc : X → D) (rel : D → D → Bool)
    (h : ∀ u v, rel (desc u) (desc v) = decide (lt u v)) :
    (PosetCode.ofEnum lt).toData = matrixOf ((FinEnum.toList X).map desc) rel :=
  (rowsOf_enum_desc (fun u v => decide (lt u v)) desc rel h).symm

/-- **The graph code of a list of rows**: the entry `(i, j)` is the `j`-th entry of the `i`-th
row. -/
def GraphCode.ofRows (q : ℕ × List (List Bool)) : GraphCode :=
  ⟨q.1, fun i j => (q.2.getD i []).getD j false⟩

/-- A list of rows, each as long as the list, is the list of rows of the entries read from it. -/
theorem rowsOf_getD {m : ℕ} (rows : List (List Bool)) (h1 : rows.length = m)
    (h2 : ∀ r ∈ rows, r.length = m) :
    rowsOf (fun i j : Fin m => (rows.getD i []).getD j false) = rows := by
  have hmem : ∀ i (_h : i < rows.length), rows[i] ∈ rows := fun i h => List.getElem_mem (l := rows) h
  subst h1
  have hlen : ∀ i (h : i < rows.length), rows[i].length = rows.length := fun i h => h2 _ (hmem i h)
  rw [rowsOf]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < rows.length := by simpa using hi
  rw [List.getElem_map, List.getElem_finRange]
  refine List.ext_getElem (by simp [hlen i hi']) fun j hj _ => ?_
  have hj' : j < rows[i].length := by rw [hlen i hi']; simpa using hj
  rw [List.getElem_map, List.getElem_finRange]
  show (rows.getD i []).getD j false = rows[i][j]
  rw [List.getD_eq_getElem rows [] hi', List.getD_eq_getElem rows[i] false hj']

/-- **The code of the graph of a list of rows** is the list of rows, when each row has an entry
for every vertex. -/
theorem GraphCode.ofRows_toData {m : ℕ} {rows : List (List Bool)} (h1 : rows.length = m)
    (h2 : ∀ r ∈ rows, r.length = m) : (GraphCode.ofRows (m, rows)).toData = (m, rows) := by
  unfold GraphCode.ofRows GraphCode.toData
  rw [rowsOf_getD rows h1 h2]

/-- The matrix of a relation on a list has a row of the length of the list for each element. -/
theorem matrixOf_length {D : Type} (L : List D) (rel : D → D → Bool) :
    (matrixOf L rel).2.length = L.length ∧ ∀ r ∈ (matrixOf L rel).2, r.length = L.length := by
  refine ⟨List.length_map _, fun r hr => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr
  exact List.length_map _

/-- **The graph code of the matrix of a relation on a list** has the matrix as its data. -/
theorem GraphCode.ofRows_matrixOf {D : Type} (L : List D) (rel : D → D → Bool) :
    (GraphCode.ofRows (matrixOf L rel)).toData = matrixOf L rel :=
  GraphCode.ofRows_toData (matrixOf_length L rel).1 (matrixOf_length L rel).2

namespace PTS

variable {M : CostModel} {Γ D : Type} [Code Γ] [Code D]

/-- **Matrices in polynomial time.** The matrix of a relation that runs in polynomial time, on a
list of descriptors built in polynomial time, is built in polynomial time. -/
theorem matrixOf {L : Γ → List D} {rel : Γ × D × D → Bool} (hL : PTS M L) (hrel : PT M rel) :
    PTS M fun x => Param.matrixOf (L x) fun a b => rel (x, a, b) := by
  have hshape : PTS M fun q : (Γ × D) × D => (q.1.1, q.1.2, q.2) :=
    (fst.comp fst).pair ((fst.comp snd).pair snd)
  have hr : PTS M fun q : (Γ × D) × D => rel (q.1.1, q.1.2, q.2) :=
    of_bool (hshape.1.comp hrel hshape.2)
  have hrow : PTS M fun q : (Γ × List D) × D => q.1.2.map fun b => rel (q.1.1, q.2, b) :=
    ((((fst.comp fst).pair snd).pair (fst.comp snd)).comp (map hr)).of_eq fun _ => rfl
  exact ((hL.comp length).pair (((ident.pair hL).pair hL).comp (map hrow))).of_eq fun _ => rfl

/-- **Graph codes of lists of rows are built in polynomial time.** -/
theorem ofRows : PTS M GraphCode.ofRows := by
  have h2 : PTS M fun q : ℕ × List (List Bool) =>
      (q.1, (List.range q.1).map fun a => (List.range q.1).map fun b =>
        (q.2.getD a []).getD b false) := by
    pts
  refine h2.recode fun q => ?_
  have h3 : rowsOf (fun i j : Fin q.1 => (q.2.getD i []).getD j false) =
      (List.range q.1).map fun a => (List.range q.1).map fun b => (q.2.getD a []).getD b false :=
    rowsOf_eq_range _ (fun a b => (q.2.getD a []).getD b false) fun _ _ => rfl
  show enc (q.1, rowsOf (fun i j : Fin q.1 => (q.2.getD i []).getD j false)) = _
  rw [h3]

end PTS

end Param

end HasseTreedepth
