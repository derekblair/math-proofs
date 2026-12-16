import MathProofs.HasseTreedepth.FellowsReduction
import MathProofs.HasseTreedepth.Main
import MathProofs.HasseTreedepth.Parameterized
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The corollary: Hasse-treedepth hardness relative to a cost model

Instances are encoded concretely: a relation as a Boolean matrix on `Fin N` (`PosetCode`), a poset
as a code of a strict partial order (`Poset`), and a Multicolored Clique instance as a Boolean
adjacency matrix on `Fin n` with a coloring by `Fin k` (`MCCCode`). Running times are measured in
an abstract `CostModel` (`Parameterized.lean`).

* `posets`: posets of size `N`, parameterized by the treedepth of the Hasse diagram plus the
  height; `posetsTd`: by the treedepth alone.
* `divExt`: given a poset `P` and a number `p`, does `p` divide `e(P)`? It is FPT when `e(P)` is
  computable in FPT time (`divExt_fpt`), since `e(P) ≤ N!` has at most `N^2 + 1` bits.
* `mcc`: Multicolored Clique parameterized by `k`.
* `mccQueries`: for `k ≥ 2`, the instance of Fellows et al. (`Fellows.eqGraph`, treedepth at most
  `r + 3` with `r = 2 k^3 + 4 k^2`) and, for every prime `p` of the window, the poset of
  `hasseTreedepth_reduction` with `p`. `mccQueries_correct`: `G` has a multicolored clique iff
  some query has answer "no". The parameters, sizes and number of the queries are bounded by a
  function of `k`, a polynomial in `n + k`, and a polynomial in `n + k`.
* `BuildsQueries M`: some function computable in FPT time in `M` returns, for every instance,
  queries that agree with `mccQueries` up to relabeling the elements of each poset. This is the
  running time of the construction, which is not formalized. Only the labeling of the poset
  elements in `PosetCode.ofRel` uses choice, and `QueryEquiv` ignores it; the rest of the
  construction involves none (`Fellows.idx` is the rank of a vertex), so a program can produce
  such queries.
* `mccReduction`: from such a function, an FPT truth-table reduction from `mcc` to `divExt`.
* `fpt_of_w1` and `fpt_of_w1_td` (**Corollary 1.2**): in every cost model, if every problem of a
  class `W1` has an FPT reduction to Multicolored Clique (for `W1 = W[1]` this is the cited
  W[1]-hardness of Multicolored Clique), if `BuildsQueries M`, and if `e(P)` is computable for
  posets in time `f(t) * (N + 1)^c`, with `t` the Hasse-diagram treedepth plus the height or the
  treedepth alone, then every problem of `W1` is FPT.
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
    TreedepthLE (HasseAdj lt') d := by
  obtain ⟨F⟩ := hd
  refine ⟨(F.comap φ).mono (fun a b hab => Or.inl ?_) le_rfl⟩
  exact hab.imp (covers_comap φ h).1 (covers_comap φ h).1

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

end Relabel

namespace Param

/-! ### Posets -/

/-- A poset on `Fin N`, given by a Boolean matrix. -/
structure PosetCode where
  /-- The number of elements. -/
  N : ℕ
  /-- The strict order. -/
  lt : Fin N → Fin N → Bool

namespace PosetCode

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

/-- The poset code of a finite strict order. -/
noncomputable def ofRel {X : Type u} [Fintype X] (lt : X → X → Prop) : PosetCode where
  N := Fintype.card X
  lt i j := @decide (lt ((Fintype.equivFin X).symm i) ((Fintype.equivFin X).symm j))
    (Classical.dec _)

theorem rel_ofRel {X : Type u} [Fintype X] (lt : X → X → Prop) (i j : Fin (Fintype.card X)) :
    (ofRel lt).rel i j ↔ lt ((Fintype.equivFin X).symm i) ((Fintype.equivFin X).symm j) :=
  @decide_eq_true_iff _ (Classical.dec _)

theorem count_ofRel {X : Type u} [Fintype X] [DecidableEq X] (lt : X → X → Prop) :
    (ofRel lt).count = extCount lt univ := by
  have h := extCount_map (ofRel lt).rel lt (Fintype.equivFin X).symm.toEmbedding univ
    fun a _ b _ => (rel_ofRel lt a b).symm
  have hu : (univ : Finset (Fin (ofRel lt).N)).map (Fintype.equivFin X).symm.toEmbedding =
      univ :=
    eq_univ_of_forall fun x => mem_map.2 ⟨Fintype.equivFin X x, mem_univ _, by simp⟩
  calc (ofRel lt).count = extCount lt
        ((univ : Finset (Fin (ofRel lt).N)).map (Fintype.equivFin X).symm.toEmbedding) := h.symm
    _ = extCount lt univ := congrArg (extCount lt) hu

theorem td_ofRel_le {X : Type u} [Fintype X] {lt : X → X → Prop} {d : ℕ}
    (h : TreedepthLE (HasseAdj lt) d) : (ofRel lt).td ≤ d :=
  td_le (treedepthLE_hasse_comap (Fintype.equivFin X).symm (rel_ofRel lt) h)

theorem height_ofRel_le {X : Type u} [Fintype X] {lt : X → X → Prop} {m : ℕ}
    (h : HeightLE lt m) : (ofRel lt).height ≤ m :=
  height_le (heightLE_comap (Fintype.equivFin X).symm (rel_ofRel lt) h)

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

theorem isPoset_ofRel {X : Type u} [Fintype X] (lt : X → X → Prop) [IsStrictOrder X lt] :
    (ofRel lt).IsPoset := by
  show IsStrictOrder _ _
  exact
    { irrefl := fun i h => irrefl_of lt _ ((rel_ofRel lt i i).1 h)
      trans := fun i j l hij hjl => (rel_ofRel lt i l).2
        (trans_of lt ((rel_ofRel lt i j).1 hij) ((rel_ofRel lt j l).1 hjl)) }

theorem isPoset_empty : empty.IsPoset := by
  show IsStrictOrder _ _
  exact { irrefl := fun i => i.elim0, trans := fun i => i.elim0 }

/-- Two codes are **isomorphic** when they differ by a relabeling of the elements. -/
def Iso (P Q : PosetCode) : Prop := ∃ e : Fin P.N ≃ Fin Q.N, ∀ i j, P.rel i j ↔ Q.rel (e i) (e j)

theorem Iso.symm {P Q : PosetCode} (h : P.Iso Q) : Q.Iso P := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun a b => by rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩

theorem Iso.N_eq {P Q : PosetCode} (h : P.Iso Q) : P.N = Q.N := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

theorem Iso.count_eq {P Q : PosetCode} (h : P.Iso Q) : P.count = Q.count := by
  obtain ⟨e, he⟩ := h
  have h := extCount_map P.rel Q.rel e.toEmbedding univ fun a _ b _ => (he a b).symm
  have hu : (univ : Finset (Fin P.N)).map e.toEmbedding = univ :=
    eq_univ_of_forall fun x => mem_map.2 ⟨e.symm x, mem_univ _, by simp⟩
  calc P.count = extCount Q.rel ((univ : Finset (Fin P.N)).map e.toEmbedding) := h.symm
    _ = Q.count := congrArg (extCount Q.rel) hu

theorem Iso.treedepthLE {P Q : PosetCode} (h : P.Iso Q) {d : ℕ}
    (hd : TreedepthLE (HasseAdj Q.rel) d) : TreedepthLE (HasseAdj P.rel) d := by
  obtain ⟨e, he⟩ := h
  exact treedepthLE_hasse_comap e he hd

theorem Iso.heightLE {P Q : PosetCode} (h : P.Iso Q) {m : ℕ} (hm : HeightLE Q.rel m) :
    HeightLE P.rel m := by
  obtain ⟨e, he⟩ := h
  exact heightLE_comap e he hm

theorem Iso.td_eq {P Q : PosetCode} (h : P.Iso Q) : P.td = Q.td := by
  unfold td
  congr 1
  ext d
  exact ⟨h.symm.treedepthLE, h.treedepthLE⟩

theorem Iso.height_eq {P Q : PosetCode} (h : P.Iso Q) : P.height = Q.height := by
  unfold height
  congr 1
  ext m
  exact ⟨h.symm.heightLE, h.heightLE⟩

end PosetCode

/-- A **poset**: the code of a strict partial order. -/
structure Poset where
  /-- The code. -/
  code : PosetCode
  /-- The code is a strict partial order. -/
  isPoset : code.IsPoset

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
    fun k => c1 + f k + c2 + 2 ^ cd, e + 2 * cd, fun q => ?_⟩
  obtain ⟨⟨P, hP⟩, p⟩ := q
  show c1 + t ⟨P, hP⟩ + c2 + (P.count.size + p.size + 1) ^ cd ≤
    (c1 + f (P.td + P.height) + c2 + 2 ^ cd) * (P.N + p + 1) ^ (e + 2 * cd)
  have hfP : t ⟨P, hP⟩ ≤ f (P.td + P.height) * (P.N + 1) ^ e := hf ⟨P, hP⟩
  set s := P.N + p with hs
  have hs1 := one_le_succ_pow s (e + 2 * cd)
  have b1 : t ⟨P, hP⟩ ≤ f (P.td + P.height) * (s + 1) ^ (e + 2 * cd) :=
    hfP.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) e).trans
      (succ_pow_le (by omega))))
  have hsz : P.count.size + p.size + 1 ≤ 2 * (s + 1) ^ 2 := by
    have h1 := P.size_count_le
    have hp : p.size ≤ p := Nat.size_le.2 Nat.lt_two_pow_self
    have hNN : P.N * P.N ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have hsq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
    omega
  have b2 : (P.count.size + p.size + 1) ^ cd ≤ 2 ^ cd * (s + 1) ^ (e + 2 * cd) := by
    calc (P.count.size + p.size + 1) ^ cd ≤ (2 * (s + 1) ^ 2) ^ cd := Nat.pow_le_pow_left hsz _
      _ = 2 ^ cd * (s + 1) ^ (2 * cd) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ cd * (s + 1) ^ (e + 2 * cd) := Nat.mul_le_mul_left _ (succ_pow_le (by omega))
  calc c1 + t ⟨P, hP⟩ + c2 + (P.count.size + p.size + 1) ^ cd
      ≤ c1 * (s + 1) ^ (e + 2 * cd) + f (P.td + P.height) * (s + 1) ^ (e + 2 * cd) +
          c2 * (s + 1) ^ (e + 2 * cd) + 2 ^ cd * (s + 1) ^ (e + 2 * cd) := by
        have : c1 ≤ c1 * (s + 1) ^ (e + 2 * cd) := Nat.le_mul_of_pos_right _ hs1
        have : c2 ≤ c2 * (s + 1) ^ (e + 2 * cd) := Nat.le_mul_of_pos_right _ hs1
        omega
    _ = _ := by ring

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

/-- The graph: `i ≠ j` are adjacent when the matrix has `true` at `(i, j)` or at `(j, i)`. -/
def graph (x : MCCCode) : SimpleGraph (Fin x.n) := SimpleGraph.fromRel fun i j => x.adj i j = true

instance (x : MCCCode) : DecidableRel x.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (x.adj i j = true ∨ x.adj j i = true)))

/-- The number of colors of the Equitable Coloring instance. -/
abbrev r (x : MCCCode) : ℕ := Fellows.numColors x.k

/-- The Equitable Coloring instance of Fellows et al. -/
abbrev eqG (x : MCCCode) : SimpleGraph (Fellows.EVert x.graph x.col) :=
  Fellows.eqGraph x.graph x.col

noncomputable instance (x : MCCCode) : DecidableRel x.eqG.Adj := Classical.decRel _

/-- The base of the prime window. -/
noncomputable def base (x : MCCCode) : ℕ := redBase x.eqG x.r

end MCCCode

/-- **Multicolored Clique**, parameterized by the number of classes. -/
def mcc : ParamProblem where
  I := MCCCode
  size x := x.n + x.k
  param x := x.k
  Yes x := MultiClique x.graph x.col

/-- The primes of the window `(D, cutoff D]`. -/
noncomputable def window (D : ℕ) : List ℕ :=
  (List.range (cutoff D + 1)).filter fun p => @decide (p.Prime ∧ D < p) (Classical.dec _)

theorem mem_window {D p : ℕ} : p ∈ window D ↔ p.Prime ∧ D < p ∧ p ≤ cutoff D := by
  unfold window
  rw [List.mem_filter, List.mem_range, @decide_eq_true_iff _ (Classical.dec _)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h2⟩

theorem length_window_le (D : ℕ) : (window D).length ≤ cutoff D + 1 :=
  (List.length_filter_le _ _).trans (List.length_range ▸ le_rfl)

/-- **The queries.** For `k ≥ 2`, one query for every prime `p` of the window: the poset of
`hasseTreedepth_reduction` for the instance of Fellows et al., with `p`. For `k ≤ 1` the answer is
known: `k = 0`, or `k = 1` with a vertex, gives one query with answer "no" (`2 ∤ e(∅) = 1`), and
`k = 1` without vertices gives none. -/
noncomputable def mccQueries (x : MCCCode) : List (Poset × ℕ) :=
  if 2 ≤ x.k then
    (window x.base).map fun p =>
      (⟨PosetCode.ofRel (redLt x.eqG x.r p), PosetCode.isPoset_ofRel _⟩, p)
  else if x.k = 0 ∨ 0 < x.n then [(⟨PosetCode.empty, PosetCode.isPoset_empty⟩, 2)] else []

/-- The combining function: some answer is "no". -/
def combineAnyFalse (l : List Bool) : Bool := (l.map not).any id

theorem combineAnyFalse_eq_true {l : List Bool} :
    combineAnyFalse l = true ↔ ∃ b ∈ l, b = false := by
  simp [combineAnyFalse]

theorem combineAnyFalse_runs (M : CostModel) :
    ∃ C e, M.Runs combineAnyFalse fun l => C * (l.length + 1) ^ e := by
  obtain ⟨c1, h1⟩ := M.not
  obtain ⟨c2, h2⟩ := M.any
  have h := M.comp (M.map h1) h2
  refine ⟨c1 + 1 + c2, 1, M.mono h fun l => ?_⟩
  have hs : (l.map fun _ => c1).sum = l.length * c1 := by simp
  have hl : (l.map fun b => !b).length = l.length := List.length_map _
  show (l.map fun _ => c1).sum + l.length + 1 + c2 * ((l.map fun b => !b).length + 1) ≤
    (c1 + 1 + c2) * (l.length + 1) ^ 1
  rw [hs, hl, pow_one]
  nlinarith [Nat.zero_le c1]

/-- The combined answers are "yes" iff some query has answer "no". -/
theorem combineAnyFalse_map_answer {Q : ParamProblem} (l : List Q.I) :
    combineAnyFalse (l.map Q.answer) = true ↔ ∃ q ∈ l, ¬ Q.Yes q := by
  rw [combineAnyFalse_eq_true]
  constructor
  · rintro ⟨b, hb, hbf⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    refine ⟨q, hq, fun h => ?_⟩
    rw [(Q.answer_eq_true q).2 h] at hbf
    exact Bool.noConfusion hbf
  · rintro ⟨q, hq, hn⟩
    refine ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, ?_⟩
    cases h : Q.answer q
    · rfl
    · exact absurd ((Q.answer_eq_true q).1 h) hn

/-- The answers to the queries decide Multicolored Clique. -/
theorem mccQueries_correct (x : MCCCode) :
    mcc.Yes x ↔ combineAnyFalse ((mccQueries x).map divExt.answer) = true := by
  refine Iff.trans ?_ (combineAnyFalse_map_answer (Q := divExt) (mccQueries x)).symm
  show MultiClique x.graph x.col ↔
    ∃ q : Poset × ℕ, q ∈ mccQueries x ∧ ¬ q.2 ∣ q.1.code.count
  unfold mccQueries
  split_ifs with hk h0
  · have hr : 0 < x.r := by unfold MCCCode.r Fellows.numColors; positivity
    rw [Fellows.multiClique_iff_equitable x.graph x.col (by omega),
      exists_equitable_iff_exists_prime x.eqG x.r hr]
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, h1, h2, h3⟩
      exact ⟨_, ⟨p, mem_window.2 ⟨hp, h1, h2⟩, rfl⟩, by rwa [PosetCode.count_ofRel]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hn⟩
      obtain ⟨h1, h2, h3⟩ := mem_window.1 hp
      exact ⟨p, h1, h2, h3, by rwa [PosetCode.count_ofRel] at hn⟩
  · have hyes : MultiClique x.graph x.col := by
      rcases h0 with h0 | h0
      · obtain ⟨n, k, adj, col⟩ := x
        simp only at h0
        subst h0
        exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      · have hc := (x.col ⟨0, h0⟩).isLt
        refine ⟨fun _ => ⟨0, h0⟩, fun i => ?_, fun i j hij => ?_⟩
        · have hi := i.isLt
          exact Fin.ext (by omega)
        · have hi := i.isLt
          have hj := j.isLt
          exact absurd (Fin.ext (by omega)) hij
    simp only [hyes, List.mem_singleton, true_iff]
    exact ⟨_, rfl, by rw [PosetCode.count_empty]; norm_num⟩
  · simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨y, -, -⟩
    have := (y ⟨0, by omega⟩).isLt
    omega

/-- The parameter bound of the queries: Hasse-diagram treedepth plus height. -/
def mccParamBound (k : ℕ) : ℕ :=
  Fellows.numColors k * max (Fellows.numColors k + 3) (Fellows.numColors k - 1) +
    2 * Fellows.numColors k + 6 + (3 * Fellows.numColors k + 9)

theorem mccQueries_param (x : MCCCode) :
    ∀ q ∈ mccQueries x, divExt.param q ≤ mccParamBound (mcc.param x) := by
  intro q hq
  show q.1.code.td + q.1.code.height ≤ mccParamBound x.k
  unfold mccQueries at hq
  split_ifs at hq with hk h0
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    have hr : 0 < x.r := by unfold MCCCode.r Fellows.numColors; positivity
    exact Nat.add_le_add
      (PosetCode.td_ofRel_le (treedepthLE_redLt x.eqG x.r hr
        (Fellows.treedepthLE_eqGraph x.graph x.col) p))
      (PosetCode.height_ofRel_le (heightLE_redLt x.eqG x.r p))
  · rw [List.mem_singleton] at hq
    subst hq
    simp [PosetCode.td_empty, PosetCode.height_empty]
  · simp at hq

/-- `35 (s + 1)^11 + 6 (s + 1)^3 + 2`, a bound on the vertices of the instance of Fellows et al.
plus the colors plus two. -/
def sizeA (s : ℕ) : ℕ := 35 * (s + 1) ^ 11 + 6 * (s + 1) ^ 3 + 2

/-- A bound on the primes of the window. -/
def sizeP (s : ℕ) : ℕ := cutoff (sizeA s ^ 4)

/-- A bound on the sizes of the queries. -/
def sizeQ (s : ℕ) : ℕ := sizeA s ^ 4 * (sizeP s + 1) + sizeP s + 2

theorem polyBounded_cutoff : PolyBounded cutoff :=
  (((PolyBounded.const 32).mul (PolyBounded.id.add (PolyBounded.const 1))).pow 4).mono
    fun _ => le_of_eq rfl

theorem polyBounded_sizeA : PolyBounded sizeA :=
  ((((PolyBounded.const 35).mul (PolyBounded.succ_pow 11)).add
    ((PolyBounded.const 6).mul (PolyBounded.succ_pow 3))).add (PolyBounded.const 2)).mono
    fun _ => le_of_eq rfl

theorem polyBounded_sizeP : PolyBounded sizeP :=
  (polyBounded_cutoff.comp (polyBounded_sizeA.pow 4)).mono fun _ => le_of_eq rfl

theorem polyBounded_sizeQ : PolyBounded sizeQ :=
  ((((polyBounded_sizeA.pow 4).mul (polyBounded_sizeP.add (PolyBounded.const 1))).add
    polyBounded_sizeP).add (PolyBounded.const 2)).mono fun _ => le_of_eq rfl

theorem cutoff_mono {a b : ℕ} (h : a ≤ b) : cutoff a ≤ cutoff b :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 4

/-- The instance of Fellows et al. plus its colors plus two stays below `sizeA`. -/
theorem card_eVert_add_le (x : MCCCode) :
    Fintype.card (Fellows.EVert x.graph x.col) + x.r + 2 ≤ sizeA (x.n + x.k) := by
  have h1 := Fellows.card_eVert_le x.graph x.col
  rw [Fintype.card_fin] at h1
  have h2 : x.r ≤ 6 * (x.n + x.k + 1) ^ 3 := by
    unfold MCCCode.r Fellows.numColors
    have e1 : x.k ^ 3 ≤ (x.n + x.k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have e2 : x.k ^ 2 ≤ (x.n + x.k + 1) ^ 3 :=
      (Nat.pow_le_pow_left (by omega : x.k ≤ x.n + x.k + 1) 2).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))
    omega
  unfold sizeA
  omega

theorem base_le_sizeA (x : MCCCode) (hk : 2 ≤ x.k) : x.base ≤ sizeA (x.n + x.k) ^ 4 := by
  have hr : 0 < x.r := by unfold MCCCode.r Fellows.numColors; positivity
  exact (redBase_le x.eqG x.r hr).trans
    (Nat.pow_le_pow_left (by have := card_eVert_add_le x; omega) 4)

theorem mccQueries_size (x : MCCCode) :
    ∀ q ∈ mccQueries x, divExt.size q ≤ sizeQ (mcc.size x) := by
  intro q hq
  show q.1.code.N + q.2 ≤ sizeQ (x.n + x.k)
  unfold mccQueries at hq
  split_ifs at hq with hk h0
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨-, -, hpc⟩ := mem_window.1 hp
    have hr : 0 < x.r := by unfold MCCCode.r Fellows.numColors; positivity
    have hpP : p ≤ sizeP (x.n + x.k) := hpc.trans (cutoff_mono (base_le_sizeA x hk))
    have hN := card_redPoset_le x.eqG x.r hr p
    have hA := card_eVert_add_le x
    show Fintype.card (RedPoset x.eqG x.r p) + p ≤ sizeQ (x.n + x.k)
    have : Fintype.card (RedPoset x.eqG x.r p) ≤ sizeA (x.n + x.k) ^ 4 * (sizeP (x.n + x.k) + 1) :=
      hN.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (by omega))
    unfold sizeQ
    omega
  · rw [List.mem_singleton] at hq
    subst hq
    show 0 + 2 ≤ _
    unfold sizeQ
    omega
  · simp at hq

theorem mccQueries_length (x : MCCCode) : (mccQueries x).length ≤ sizeP (mcc.size x) + 1 := by
  show _ ≤ sizeP (x.n + x.k) + 1
  unfold mccQueries
  split_ifs with hk h0
  · rw [List.length_map]
    exact (length_window_le _).trans (by have := cutoff_mono (base_le_sizeA x hk); unfold sizeP; omega)
  · simp
  · simp

/-! ### The reduction -/

/-- Two queries are **equivalent** when their posets are isomorphic and their numbers agree. -/
def QueryEquiv (q q' : Poset × ℕ) : Prop := q.1.code.Iso q'.1.code ∧ q.2 = q'.2

theorem QueryEquiv.answer_eq {q q' : divExt.I} (h : QueryEquiv q q') :
    divExt.answer q = divExt.answer q' := by
  rw [Bool.eq_iff_iff, divExt.answer_eq_true, divExt.answer_eq_true]
  show q.2 ∣ q.1.code.count ↔ q'.2 ∣ q'.1.code.count
  rw [h.1.count_eq, h.2]

theorem QueryEquiv.param_eq {q q' : divExt.I} (h : QueryEquiv q q') :
    divExt.param q = divExt.param q' := by
  show q.1.code.td + q.1.code.height = q'.1.code.td + q'.1.code.height
  rw [h.1.td_eq, h.1.height_eq]

theorem QueryEquiv.size_eq {q q' : divExt.I} (h : QueryEquiv q q') :
    divExt.size q = divExt.size q' := by
  show q.1.code.N + q.2 = q'.1.code.N + q'.2
  rw [h.1.N_eq, h.2]

theorem map_answer_eq {l l' : List divExt.I} (h : List.Forall₂ QueryEquiv l l') :
    l.map divExt.answer = l'.map divExt.answer := by
  induction h with
  | nil => rfl
  | cons hq _ ih => rw [List.map_cons, List.map_cons, ih, hq.answer_eq]

theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons.2 (Or.inl rfl), hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons.2 (Or.inr hb), h⟩

/-- **The queries are built in FPT time**, up to relabeling: some function computable in FPT time
in `M` returns, for every instance, queries equivalent one by one to those of `mccQueries`. This
is the running time of the construction, which is not formalized. -/
def BuildsQueries (M : CostModel) : Prop :=
  ∃ F : MCCCode → List (Poset × ℕ), FPTComputable M mcc.toParameterized F ∧
    ∀ x, List.Forall₂ QueryEquiv (F x) (mccQueries x)

/-- **The reduction from Multicolored Clique** to divisibility of extension counts, from a
function `F` that builds the queries. Everything but the running time of `F` is proved. -/
noncomputable def mccReduction (M : CostModel) (F : MCCCode → List (Poset × ℕ))
    (hF : FPTComputable M mcc.toParameterized F)
    (hQ : ∀ x, List.Forall₂ QueryEquiv (F x) (mccQueries x)) : TTReduction M mcc divExt where
  queries := F
  combine := combineAnyFalse
  correct x := by
    rw [map_answer_eq (hQ x)]
    exact mccQueries_correct x
  computable := hF
  combine_runs := combineAnyFalse_runs M
  paramBound := mccParamBound
  param_le x q hq := by
    obtain ⟨q', hq', he⟩ := exists_of_forall₂ (hQ x) hq
    exact he.param_eq.le.trans (mccQueries_param x q' hq')
  size_le := by
    obtain ⟨C, e, hC⟩ := polyBounded_sizeQ
    refine ⟨fun _ => C, e, fun x q hq => ?_⟩
    obtain ⟨q', hq', he⟩ := exists_of_forall₂ (hQ x) hq
    exact he.size_eq.le.trans ((mccQueries_size x q' hq').trans (hC _))
  length_le := FPTBound.of_poly (polyBounded_sizeP.add (PolyBounded.const 1)) fun x =>
    (hQ x).length_eq.le.trans (mccQueries_length x)

/-- If `e(P)` is computable in FPT time for posets and the queries are built in FPT time,
Multicolored Clique is FPT. -/
theorem mcc_fpt {M : CostModel} (hbuild : BuildsQueries M)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) : FPT M mcc :=
  let ⟨F, hF, hQ⟩ := hbuild
  (mccReduction M F hF hQ).fpt (divExt_fpt hcount)

/-- **Corollary 1.2.** Let `M` be any cost model. Suppose every problem of a class `W1` has an
FPT reduction to Multicolored Clique (for `W1 = W[1]`, the cited W[1]-hardness of Multicolored
Clique), and the queries of the reduction are built in FPT time (`BuildsQueries M`). If the
number of linear extensions of a poset `P` is computable in time `f(t) * (|P| + 1)^c`, where `t`
is the treedepth of the Hasse diagram of `P` plus its height, then every problem of `W1` is FPT. -/
theorem fpt_of_w1 (M : CostModel) (W1 : ParamProblem → Prop)
    (hW1 : ∀ P, W1 P → Nonempty (FPTReduction M P mcc)) (hbuild : BuildsQueries M)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 P → FPT M P := fun P hP =>
  let ⟨R⟩ := hW1 P hP
  R.fpt (mcc_fpt hbuild hcount)

/-- **Corollary 1.2, treedepth alone.** The same with `t` the treedepth of the Hasse diagram. -/
theorem fpt_of_w1_td (M : CostModel) (W1 : ParamProblem → Prop)
    (hW1 : ∀ P, W1 P → Nonempty (FPTReduction M P mcc)) (hbuild : BuildsQueries M)
    (hcount : FPTComputable M posetsTd fun P : Poset => P.code.count) :
    ∀ P, W1 P → FPT M P := by
  have h : FPTComputable M (posetsTd.withParam fun P : Poset => P.code.td + P.code.height)
      fun P : Poset => P.code.count :=
    FPTComputable.withParam (g := fun m => m) hcount fun P =>
      show P.code.td ≤ P.code.td + P.code.height from Nat.le_add_right _ _
  exact fpt_of_w1 M W1 hW1 hbuild h

end Param

end HasseTreedepth
