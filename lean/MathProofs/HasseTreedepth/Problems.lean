import MathProofs.HasseTreedepth.Height
import MathProofs.HasseTreedepth.ListEquitable
import MathProofs.HasseTreedepth.ColoringProblems
import MathProofs.HasseTreedepth.Parameterized
import Mathlib.Data.FinEnum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The problems of the corollary, with their codes

Instances are encoded concretely, each with a fixed `Code` (`Codes.lean`):

* `PosetCode`: a relation on `Fin N` as a Boolean matrix, coded as `N` and its rows;
  `Poset`: the code of a strict partial order.
* `GraphCode`: a graph on `Fin m` as a Boolean adjacency matrix, coded as `m` and its rows.
* `MCCCode`: a Multicolored Clique instance, a Boolean adjacency matrix on `Fin n` with a coloring
  by `Fin k`, coded as `n`, `k`, the rows and the list of colors.

`PosetCode.ofEnum` and `GraphCode.ofGraph` write a relation or a graph on a type with an explicit
enumeration (`FinEnum`) as a matrix: no choice is involved. Counting, treedepth, height, strict
orders and equitable colorings transfer along the enumeration.

* `posets`: posets of size `N`, parameterized by the treedepth of the Hasse diagram plus the
  height; `posetsTd`: by the treedepth alone.
* `divExt`: given a poset `P` and a number `p`, does `p` divide `e(P)`? It is FPT when `e(P)` is
  computable in FPT time (`divExt_fpt`), since `e(P) ≤ N!` has at most `N^2 + 1` bits.
* `mcc`: Multicolored Clique parameterized by `k`; the code of an instance has size at most
  `16 (n + k + 1)^2` (`MCCCode.csize_le`).
-/

universe u v

namespace HasseTreedepth

open Finset

/-! ### Relabeling -/

section Relabel

variable {X : Type u} {Y : Type v}

/-- An elimination forest pulled back along an equivalence. -/
def ElimForest.comap {adj : X → X → Prop} {d : ℕ} (F : ElimForest X adj d) (φ : Y ≃ X) :
    ElimForest Y (fun a b => adj (φ a) (φ b)) d where
  parent a := (F.parent (φ a)).map φ.symm
  depth a := F.depth (φ a)
  depth_root a ha := F.depth_root _ (by simpa using ha)
  depth_parent a b hab := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hab
    rw [Equiv.apply_symm_apply]
    exact F.depth_parent _ _ hc
  depth_le a := F.depth_le _
  comparable a b hab := by
    have hlift : ∀ {u w : X}, Anc F.parent u w →
        Anc (fun a => (F.parent (φ a)).map φ.symm) (φ.symm u) (φ.symm w) :=
      fun h => anc_lift φ.symm (fun u w huw => by simp [huw]) h
    refine (F.comparable _ _ hab).imp (fun h => ?_) (fun h => ?_)
    · simpa using hlift h
    · simpa using hlift h

/-- Treedepth is invariant under relabeling. -/
theorem treedepthLE_comap {adj : X → X → Prop} {adj' : Y → Y → Prop} (φ : Y ≃ X)
    (h : ∀ a b, adj' a b → adj (φ a) (φ b)) {d : ℕ} (hd : TreedepthLE adj d) :
    TreedepthLE adj' d := by
  obtain ⟨F⟩ := hd
  exact ⟨(F.comap φ).mono (fun a b hab => Or.inl (h a b hab)) le_rfl⟩

theorem covers_comap {lt : X → X → Prop} {lt' : Y → Y → Prop} (φ : Y ≃ X)
    (h : ∀ a b, lt' a b ↔ lt (φ a) (φ b)) {a b : Y} : Covers lt' a b ↔ Covers lt (φ a) (φ b) := by
  unfold Covers
  rw [h]
  refine and_congr_right fun _ => ⟨fun H z hz hzb => ?_, fun H z hz hzb => ?_⟩
  · exact H (φ.symm z) ((h _ _).2 (by simpa using hz)) ((h _ _).2 (by simpa using hzb))
  · exact H (φ z) ((h _ _).1 hz) ((h _ _).1 hzb)

/-- Treedepth of the Hasse diagram is invariant under relabeling. -/
theorem treedepthLE_hasse_comap {lt : X → X → Prop} {lt' : Y → Y → Prop} (φ : Y ≃ X)
    (h : ∀ a b, lt' a b ↔ lt (φ a) (φ b)) {d : ℕ} (hd : TreedepthLE (HasseAdj lt) d) :
    TreedepthLE (HasseAdj lt') d :=
  treedepthLE_comap φ (fun _ _ hab => hab.imp (covers_comap φ h).1 (covers_comap φ h).1) hd

/-- Height is invariant under relabeling. -/
theorem heightLE_comap {lt : X → X → Prop} {lt' : Y → Y → Prop} (φ : Y ≃ X)
    (h : ∀ a b, lt' a b ↔ lt (φ a) (φ b)) {m : ℕ} (hm : HeightLE lt m) : HeightLE lt' m := by
  intro S hS
  have := hm (S.map φ.toEmbedding) (by
    simp only [mem_map_equiv]
    intro a ha b hb hab
    have := hS _ ha _ hb (fun e => hab (by simpa using congrArg φ e))
    simpa [h] using this)
  rwa [card_map] at this

/-- An elimination forest of an empty type. -/
def ElimForest.ofIsEmpty [IsEmpty X] (adj : X → X → Prop) (d : ℕ) : ElimForest X adj d where
  parent a := isEmptyElim a
  depth a := isEmptyElim a
  depth_root a := isEmptyElim a
  depth_parent a := isEmptyElim a
  depth_le a := isEmptyElim a
  comparable a := isEmptyElim a

/-- Equitable colorings are invariant under relabeling. -/
theorem equitable_comap [Fintype X] [Fintype Y] {r : ℕ} {G : SimpleGraph X} {G' : SimpleGraph Y}
    (φ : Y ≃ X) (h : ∀ a b, G'.Adj a b ↔ G.Adj (φ a) (φ b)) {c : X → Fin r}
    (hc : Equitable G c) : Equitable G' (fun a => c (φ a)) := by
  refine ⟨fun a b hab => hc.1 _ _ ((h a b).1 hab), fun i j => ?_⟩
  have hcard : ∀ i, (univ.filter fun a => c (φ a) = i).card = (univ.filter fun v => c v = i).card :=
    fun i => card_nbij' (fun a => φ a) (fun v => φ.symm v) (by intro a ha; simpa using ha)
      (by intro v hv; simpa using hv) (by intro a _; simp) (by intro v _; simp)
  rw [hcard, hcard]
  exact hc.2 i j

theorem exists_equitable_congr [Fintype X] [Fintype Y] {r : ℕ} {G : SimpleGraph X}
    {G' : SimpleGraph Y} (φ : Y ≃ X) (h : ∀ a b, G'.Adj a b ↔ G.Adj (φ a) (φ b)) :
    (∃ c : X → Fin r, Equitable G c) ↔ ∃ c : Y → Fin r, Equitable G' c := by
  refine ⟨fun ⟨c, hc⟩ => ⟨_, equitable_comap φ h hc⟩, fun ⟨c, hc⟩ => ⟨_, equitable_comap φ.symm
    (fun a b => by rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]) hc⟩⟩

end Relabel

namespace Param

/-! ### Boolean matrices -/

/-- The rows of a Boolean matrix on `Fin N`. -/
def rowsOf {N : ℕ} (f : Fin N → Fin N → Bool) : List (List Bool) :=
  (List.finRange N).map fun i => (List.finRange N).map (f i)

theorem map_finRange_injective {N : ℕ} {β : Type*} :
    Function.Injective fun f : Fin N → β => (List.finRange N).map f := by
  intro f g h
  funext i
  exact (List.map_inj_left.1 h) i (List.mem_finRange i)

theorem rowsOf_injective {N : ℕ} : Function.Injective (rowsOf (N := N)) := by
  intro f g h
  funext i
  exact map_finRange_injective (congrFun (map_finRange_injective h) i)

theorem csize_rowsOf_le {N : ℕ} (f : Fin N → Fin N → Bool) :
    csize (rowsOf f) ≤ 4 * (N + 1) ^ 2 := by
  have hrow : ∀ i, csize ((List.finRange N).map (f i)) ≤ 3 * N + 1 := by
    intro i
    rw [csize_list, List.length_map, List.length_finRange]
    have := sum_map_le_of_mem (B := 2) (l := (List.finRange N).map (f i)) (v := csize)
      fun b _ => csize_bool_le b
    rw [List.length_map, List.length_finRange] at this
    omega
  have h := sum_map_le_of_mem (B := 3 * N + 1) (l := rowsOf f) (v := csize) fun l hl => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
    exact hrow i
  unfold rowsOf at h ⊢
  rw [csize_list, List.length_map, List.length_finRange]
  rw [List.length_map, List.length_finRange] at h
  nlinarith

/-! ### Posets -/

/-- A relation on `Fin N`, given by a Boolean matrix. -/
structure PosetCode where
  /-- The number of elements. -/
  N : ℕ
  /-- The strict order. -/
  lt : Fin N → Fin N → Bool

namespace PosetCode

/-- The data of a code: `N` and the rows of the matrix. -/
def toData (P : PosetCode) : ℕ × List (List Bool) := (P.N, rowsOf P.lt)

theorem toData_injective : Function.Injective toData := by
  rintro ⟨N, lt⟩ ⟨N', lt'⟩ h
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [rowsOf_injective h]

instance : Code PosetCode := Code.via toData toData_injective

/-- The order relation. -/
def rel (P : PosetCode) (i j : Fin P.N) : Prop := P.lt i j = true

/-- The number of linear extensions. -/
noncomputable def count (P : PosetCode) : ℕ := extCount P.rel univ

/-- The treedepth of the Hasse diagram. -/
noncomputable def td (P : PosetCode) : ℕ := sInf {d | TreedepthLE (HasseAdj P.rel) d}

/-- The height. -/
noncomputable def height (P : PosetCode) : ℕ := sInf {h | HeightLE P.rel h}

theorem td_le {P : PosetCode} {d : ℕ} (h : TreedepthLE (HasseAdj P.rel) d) : P.td ≤ d :=
  Nat.sInf_le h

theorem height_le {P : PosetCode} {m : ℕ} (h : HeightLE P.rel m) : P.height ≤ m :=
  Nat.sInf_le h

/-- At most `N^2 + 1` bits. -/
theorem size_count_le (P : PosetCode) : P.count.size ≤ P.N * P.N + 1 := by
  rw [Nat.size_le]
  have h1 : P.count ≤ P.N.factorial := by
    have := extCount_le_factorial (lt := P.rel) (univ : Finset (Fin P.N))
    rwa [card_univ, Fintype.card_fin] at this
  have h2 : P.N.factorial ≤ P.N ^ P.N := Nat.factorial_le_pow _
  have h3 : P.N ^ P.N ≤ (2 ^ P.N) ^ P.N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [← pow_mul] at h3
  have h4 : 2 ^ (P.N * P.N) < 2 ^ (P.N * P.N + 1) := Nat.pow_lt_pow_succ (by norm_num)
  omega

theorem csize_le (P : PosetCode) : csize P ≤ P.N + 2 + 4 * (P.N + 1) ^ 2 := by
  have h := csize_rowsOf_le P.lt
  show csize P.N + csize (rowsOf P.lt) + 1 ≤ _
  rw [csize_nat]
  omega

theorem N_le_csize (P : PosetCode) : P.N ≤ csize P := by
  show P.N ≤ csize P.N + csize (rowsOf P.lt) + 1
  rw [csize_nat]
  omega

/-- The empty poset. -/
def empty : PosetCode := ⟨0, fun i => i.elim0⟩

theorem count_empty : empty.count = 1 := by
  unfold count
  have : (univ : Finset (Fin empty.N)) = ∅ := by
    ext i
    exact i.elim0
  rw [this, extCount, exts_empty, card_singleton]

theorem td_empty : empty.td = 0 :=
  Nat.eq_zero_of_le_zero (td_le ⟨ElimForest.ofIsEmpty (X := Fin 0) _ 0⟩)

theorem height_empty : empty.height = 0 :=
  Nat.eq_zero_of_le_zero (height_le fun _ _ =>
    (card_eq_zero.2 (eq_empty_of_forall_notMem fun i => i.elim0)).le)

/-- The code is a strict partial order. -/
def IsPoset (P : PosetCode) : Prop := IsStrictOrder (Fin P.N) P.rel

theorem isPoset_empty : empty.IsPoset := by
  show IsStrictOrder _ _
  exact { irrefl := fun i => i.elim0, trans := fun i => i.elim0 }

/-! #### Codes of relations along an equivalence -/

section Equiv

variable {X : Type u} {P : PosetCode} {lt : X → X → Prop} (e : Fin P.N ≃ X)
  (h : ∀ i j, P.rel i j ↔ lt (e i) (e j))
include h

theorem count_eq_of_equiv [Fintype X] [DecidableEq X] : P.count = extCount lt univ := by
  have h' := extCount_map P.rel lt e.toEmbedding univ fun a _ b _ => (h a b).symm
  have hu : (univ : Finset (Fin P.N)).map e.toEmbedding = univ :=
    eq_univ_of_forall fun x => mem_map.2 ⟨e.symm x, mem_univ _, by simp⟩
  calc P.count = extCount lt ((univ : Finset (Fin P.N)).map e.toEmbedding) := h'.symm
    _ = extCount lt univ := congrArg (extCount lt) hu

theorem td_le_of_equiv {d : ℕ} (hd : TreedepthLE (HasseAdj lt) d) : P.td ≤ d :=
  td_le (treedepthLE_hasse_comap e h hd)

theorem height_le_of_equiv {m : ℕ} (hm : HeightLE lt m) : P.height ≤ m :=
  height_le (heightLE_comap e h hm)

theorem isPoset_of_equiv [IsStrictOrder X lt] : P.IsPoset := by
  show IsStrictOrder _ _
  exact
    { irrefl := fun i hi => irrefl_of lt _ ((h i i).1 hi)
      trans := fun i j l hij hjl => (h i l).2 (trans_of lt ((h i j).1 hij) ((h j l).1 hjl)) }

end Equiv

/-! #### Relations on enumerated types -/

section Enum

variable {X : Type} [FinEnum X]

/-- **The code of a relation** on a type with an explicit enumeration: element `i` of `Fin N` is
the `i`-th element of the enumeration. -/
def ofEnum (lt : X → X → Prop) [DecidableRel lt] : PosetCode where
  N := FinEnum.card X
  lt i j := decide (lt (FinEnum.equiv.symm i) (FinEnum.equiv.symm j))

theorem rel_ofEnum (lt : X → X → Prop) [DecidableRel lt] (i j : Fin (ofEnum lt).N) :
    (ofEnum lt).rel i j ↔ lt (FinEnum.equiv.symm i) (FinEnum.equiv.symm j) :=
  decide_eq_true_iff

theorem count_ofEnum [Fintype X] [DecidableEq X] (lt : X → X → Prop) [DecidableRel lt] :
    (ofEnum lt).count = extCount lt univ :=
  count_eq_of_equiv (P := ofEnum lt) FinEnum.equiv.symm (rel_ofEnum lt)

theorem td_ofEnum_le {lt : X → X → Prop} [DecidableRel lt] {d : ℕ}
    (hd : TreedepthLE (HasseAdj lt) d) : (ofEnum lt).td ≤ d :=
  td_le_of_equiv (P := ofEnum lt) FinEnum.equiv.symm (rel_ofEnum lt) hd

theorem height_ofEnum_le {lt : X → X → Prop} [DecidableRel lt] {m : ℕ} (hm : HeightLE lt m) :
    (ofEnum lt).height ≤ m :=
  height_le_of_equiv (P := ofEnum lt) FinEnum.equiv.symm (rel_ofEnum lt) hm

theorem isPoset_ofEnum (lt : X → X → Prop) [DecidableRel lt] [IsStrictOrder X lt] :
    (ofEnum lt).IsPoset :=
  isPoset_of_equiv (P := ofEnum lt) FinEnum.equiv.symm (rel_ofEnum lt)

theorem N_ofEnum [Fintype X] (lt : X → X → Prop) [DecidableRel lt] :
    (ofEnum lt).N = Fintype.card X :=
  FinEnum.card_eq_fintypeCard

end Enum

end PosetCode

/-- A **poset**: the code of a strict partial order. -/
structure Poset where
  /-- The code. -/
  code : PosetCode
  /-- The code is a strict partial order. -/
  isPoset : code.IsPoset

theorem Poset.code_injective : Function.Injective Poset.code := by
  rintro ⟨P, _⟩ ⟨Q, _⟩ h
  cases h
  rfl

instance : Code Poset := Code.via Poset.code Poset.code_injective

/-- Posets parameterized by the treedepth of the Hasse diagram plus the height. -/
noncomputable def posets : Parameterized where
  I := Poset
  size P := P.code.N
  param P := P.code.td + P.code.height

/-- Posets parameterized by the treedepth of the Hasse diagram alone. -/
noncomputable def posetsTd : Parameterized := posets.withParam fun P : Poset => P.code.td

/-- **Divisibility of the extension count**: does `p` divide `e(P)`? Parameterized by the
Hasse-diagram treedepth plus the height of `P`. -/
noncomputable def divExt : ParamProblem where
  I := Poset × ℕ
  size q := q.1.code.N + q.2
  param q := q.1.code.td + q.1.code.height
  Yes q := q.2 ∣ q.1.code.count

/-- **Counting decides divisibility.** If `e(P)` is computable in FPT time for posets, then so is
divisibility of `e(P)`. -/
theorem divExt_fpt {M : CostModel} (h : FPTComputable M posets fun P : Poset => P.code.count) :
    FPT M divExt := by
  obtain ⟨t, ht, f, e, hf⟩ := h
  obtain ⟨c1, h1⟩ := M.fst (α := Poset) (β := ℕ)
  obtain ⟨c2, h2⟩ := M.snd (α := Poset) (β := ℕ)
  obtain ⟨cd, hd⟩ := M.dvd
  have hrun := M.comp (M.pair (M.comp h1 ht) h2) hd
  refine ⟨fun q => decide (q.2 ∣ q.1.code.count), fun q => decide_eq_true_iff, _, hrun,
    fun k => c1 + f k + c2 + cd * 4, e + 4, fun q => ?_⟩
  obtain ⟨⟨P, hP⟩, p⟩ := q
  show c1 + t ⟨P, hP⟩ + c2 + cd * (P.count.size + p.size + 1) ^ 2 ≤
    (c1 + f (P.td + P.height) + c2 + cd * 4) * (P.N + p + 1) ^ (e + 4)
  have hfP : t ⟨P, hP⟩ ≤ f (P.td + P.height) * (P.N + 1) ^ e := hf ⟨P, hP⟩
  set s := P.N + p with hs
  have hs1 := one_le_succ_pow s (e + 4)
  have b1 : t ⟨P, hP⟩ ≤ f (P.td + P.height) * (s + 1) ^ (e + 4) :=
    hfP.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) e).trans
      (succ_pow_le (by omega))))
  have hsz : P.count.size + p.size + 1 ≤ 2 * (s + 1) ^ 2 := by
    have h1 := P.size_count_le
    have hp : p.size ≤ p := Nat.size_le.2 Nat.lt_two_pow_self
    have hNN : P.N * P.N ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have hsq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
    omega
  have b2 : cd * (P.count.size + p.size + 1) ^ 2 ≤ cd * 4 * (s + 1) ^ (e + 4) := by
    calc cd * (P.count.size + p.size + 1) ^ 2 ≤ cd * (2 * (s + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz _)
      _ = cd * 4 * (s + 1) ^ 4 := by ring
      _ ≤ cd * 4 * (s + 1) ^ (e + 4) := Nat.mul_le_mul_left _ (succ_pow_le (by omega))
  calc c1 + t ⟨P, hP⟩ + c2 + cd * (P.count.size + p.size + 1) ^ 2
      ≤ c1 * (s + 1) ^ (e + 4) + f (P.td + P.height) * (s + 1) ^ (e + 4) +
          c2 * (s + 1) ^ (e + 4) + cd * 4 * (s + 1) ^ (e + 4) := by
        have : c1 ≤ c1 * (s + 1) ^ (e + 4) := Nat.le_mul_of_pos_right _ hs1
        have : c2 ≤ c2 * (s + 1) ^ (e + 4) := Nat.le_mul_of_pos_right _ hs1
        omega
    _ = _ := by ring

/-! ### Graphs -/

/-- A graph on `Fin m`, given by a Boolean adjacency matrix. -/
structure GraphCode where
  /-- The number of vertices. -/
  m : ℕ
  /-- The adjacency matrix. -/
  adj : Fin m → Fin m → Bool

namespace GraphCode

/-- The data of a code: `m` and the rows of the matrix. -/
def toData (g : GraphCode) : ℕ × List (List Bool) := (g.m, rowsOf g.adj)

theorem toData_injective : Function.Injective toData := by
  rintro ⟨m, adj⟩ ⟨m', adj'⟩ h
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [rowsOf_injective h]

instance : Code GraphCode := Code.via toData toData_injective

/-- The graph: `i ≠ j` are adjacent when the matrix has `true` at `(i, j)` or at `(j, i)`. -/
def graph (g : GraphCode) : SimpleGraph (Fin g.m) := SimpleGraph.fromRel fun i j => g.adj i j = true

instance (g : GraphCode) : DecidableRel g.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (g.adj i j = true ∨ g.adj j i = true)))

theorem csize_le (g : GraphCode) : csize g ≤ g.m + 2 + 4 * (g.m + 1) ^ 2 := by
  have h := csize_rowsOf_le g.adj
  show csize g.m + csize (rowsOf g.adj) + 1 ≤ _
  rw [csize_nat]
  omega

theorem m_le_csize (g : GraphCode) : g.m ≤ csize g := by
  show g.m ≤ csize g.m + csize (rowsOf g.adj) + 1
  rw [csize_nat]
  omega

/-- **The code of a graph** on a type with an explicit enumeration. -/
def ofGraph {X : Type} [FinEnum X] (G : SimpleGraph X) [DecidableRel G.Adj] : GraphCode where
  m := FinEnum.card X
  adj i j := decide (G.Adj (FinEnum.equiv.symm i) (FinEnum.equiv.symm j))

theorem adj_ofGraph {X : Type} [FinEnum X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (i j : Fin (ofGraph G).m) :
    (ofGraph G).graph.Adj i j ↔ G.Adj (FinEnum.equiv.symm i) (FinEnum.equiv.symm j) := by
  simp only [graph, ofGraph, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun hij => G.loopless.irrefl _ (by rwa [hij] at h), Or.inl h⟩

theorem m_ofGraph {X : Type} [FinEnum X] [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] :
    (ofGraph G).m = Fintype.card X :=
  FinEnum.card_eq_fintypeCard

end GraphCode

/-! ### Multicolored Clique -/

/-- A Multicolored Clique instance: a Boolean adjacency matrix on `Fin n` and `k` classes. -/
structure MCCCode where
  /-- The number of vertices. -/
  n : ℕ
  /-- The number of classes. -/
  k : ℕ
  /-- The adjacency matrix. -/
  adj : Fin n → Fin n → Bool
  /-- The classes. -/
  col : Fin n → Fin k

namespace MCCCode

/-- The data of a code: `n`, `k`, the rows of the matrix and the list of classes. -/
def toData (x : MCCCode) : ℕ × ℕ × List (List Bool) × List ℕ :=
  (x.n, x.k, rowsOf x.adj, (List.finRange x.n).map fun i => (x.col i).val)

theorem toData_injective : Function.Injective toData := by
  rintro ⟨n, k, adj, col⟩ ⟨n', k', adj', col'⟩ h
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h1, h2⟩ := h
  rw [rowsOf_injective h1]
  have : col = col' := funext fun i => Fin.ext (congrFun (map_finRange_injective h2) i)
  rw [this]

instance : Code MCCCode := Code.via toData toData_injective

/-- The graph: `i ≠ j` are adjacent when the matrix has `true` at `(i, j)` or at `(j, i)`. -/
def graph (x : MCCCode) : SimpleGraph (Fin x.n) := SimpleGraph.fromRel fun i j => x.adj i j = true

instance (x : MCCCode) : DecidableRel x.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (x.adj i j = true ∨ x.adj j i = true)))

/-- The code of an instance has size at most `16 (n + k + 1)^2`. -/
theorem csize_le (x : MCCCode) : csize x ≤ 16 * (x.n + x.k + 1) ^ 2 := by
  have h1 := csize_rowsOf_le x.adj
  have hcol : ∀ v ∈ (List.finRange x.n).map fun i => (x.col i).val, csize v ≤ x.k := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    rw [csize_nat]
    exact (x.col i).isLt
  have h2 := sum_map_le_of_mem hcol
  rw [List.length_map, List.length_finRange] at h2
  have h3 : csize ((List.finRange x.n).map fun i => (x.col i).val) ≤ x.n * x.k + x.n + 1 := by
    rw [csize_list, List.length_map, List.length_finRange]
    omega
  show csize x.n + (csize x.k + (csize (rowsOf x.adj) +
    csize ((List.finRange x.n).map fun i => (x.col i).val) + 1) + 1) + 1 ≤ _
  rw [csize_nat, csize_nat]
  have h4 : x.n * x.k ≤ (x.n + x.k + 1) ^ 2 := by nlinarith
  have h5 : (x.n + 1) ^ 2 ≤ (x.n + x.k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h6 : x.n + x.k + 1 ≤ (x.n + x.k + 1) ^ 2 := by nlinarith
  have h7 : (x.n + 1) ^ 2 = x.n * x.n + 2 * x.n + 1 := by ring
  omega

theorem n_add_k_le_csize (x : MCCCode) : x.n + x.k ≤ csize x := by
  show x.n + x.k ≤ csize x.n + (csize x.k + (csize (rowsOf x.adj) +
    csize ((List.finRange x.n).map fun i => (x.col i).val) + 1) + 1) + 1
  rw [csize_nat, csize_nat]
  omega

end MCCCode

/-- **Multicolored Clique**, parameterized by the number of classes. -/
def mcc : ParamProblem where
  I := MCCCode
  size x := x.n + x.k
  param x := x.k
  Yes x := MultiClique x.graph x.col

/-- The codes of Multicolored Clique instances have size polynomial in `n + k`. -/
theorem polyIn_csize_mcc : PolyIn (fun x : mcc.I => csize x) mcc.size :=
  ⟨16, 2, fun x => x.csize_le⟩

end Param

end HasseTreedepth
