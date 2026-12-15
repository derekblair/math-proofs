import MathProofs.URMTreewidth.Certificate
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum

/-!
# Tightness Reduction: Directed Feedback Vertex Set to Bipartite URM

Formalizes the exact reduction from loopless Directed Feedback Vertex Set (DFVS) to
unweighted bipartite Uniquely Restricted Matching (URM) from PR #145:
1. `Digraph V`: finite loopless simple digraph with induced DAG predicate `IsInducedDAG`,
   exact topological-order equivalence `isInducedDAG_iff_exists_topoOrder`, maximum induced
   DAG size `maxInducedDAG`, and minimum feedback vertex set size `dfvs`.
2. `gadgetGraph D`: the 4-cycle bipartite gadget graph on `2 |V| + 2 |A|` vertices
   (`a_v, b_v` per vertex `v`, `s_e, t_e` per arc `e = (u, v)`), proved strictly bipartite
   (`gadgetGraph_bipartite`).
3. `maxCardURM_gadgetGraph_eq`: exact optimality transfer
   `maxCardURM (gadgetGraph D) = D.arcs.card + maxInducedDAG D`
   (equivalently `D.arcs.card + Fintype.card V - dfvs D`), proved unconditionally in both
   directions via `exists_rankCert_of_isUniquelyRestricted` and
   `isUniquelyRestricted_of_rankCert`.
4. `TreeDecomp` and `gadgetTreeDecomp_width_le`: explicit tree decomposition lifting from a
   width-`t` tree decomposition of the underlying undirected graph of `D` to a valid tree
   decomposition of `gadgetGraph D` of width at most `max (2 * t + 1) 2`, showing the
   `2^{O(t log(t + 1))} n` bound is ETH-tight even on bipartite graphs.
-/

namespace URMTreewidth

open Finset Relation

section Digraphs

/-- A finite loopless simple directed graph on vertex type `V`. -/
structure Digraph (V : Type*) [DecidableEq V] where
  arcs : Finset (V × V)
  loopless : ∀ e ∈ arcs, e.1 ≠ e.2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One directed step inside an induced vertex subset `U ⊆ V`. -/
def DirStep (D : Digraph V) (U : Finset V) (u v : V) : Prop :=
  u ∈ U ∧ v ∈ U ∧ (u, v) ∈ D.arcs

/-- `U` induces a directed acyclic graph in `D` iff `D[U]` contains no directed cycle. -/
def IsInducedDAG (D : Digraph V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ¬ TransGen (DirStep D U) u u

/-- Every nonempty finite induced DAG has a source (a vertex with no incoming arc from `U`). -/
private lemma exists_source_of_isInducedDAG {D : Digraph V} {U : Finset V}
    (hdag : IsInducedDAG D U) (hne : U.Nonempty) :
    ∃ s ∈ U, ∀ u ∈ U, (u, s) ∉ D.arcs := by
  by_contra hno
  push Not at hno
  -- Construct an infinite backward chain in `U`; by pigeonhole on `U.card + 1` steps, a repeat
  -- yields a directed cycle in `D[U]`.
  choose pred hpred_mem hpred_arc using hno
  obtain ⟨v₀, hv₀⟩ := hne
  let f : {x : V // x ∈ U} → {x : V // x ∈ U} := fun x => ⟨pred x.1 x.2, hpred_mem x.1 x.2⟩
  let walk : ℕ → {x : V // x ∈ U} := fun n => f^[n] ⟨v₀, hv₀⟩
  have hstep : ∀ n, DirStep D U (walk (n + 1)).1 (walk n).1 := by
    intro n
    have hEq : walk (n + 1) = f (walk n) := Function.iterate_succ_apply' f n ⟨v₀, hv₀⟩
    rw [hEq]
    exact ⟨(f (walk n)).2, (walk n).2, hpred_arc (walk n).1 (walk n).2⟩
  have hreach : ∀ a b, a < b → TransGen (DirStep D U) (walk b).1 (walk a).1 := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction k with
    | zero => exact .single (hstep a)
    | succ k ih =>
      have : a + (k + 1) + 1 = (a + k + 1) + 1 := by omega
      rw [this]
      exact (TransGen.single (hstep (a + k + 1))).trans (ih (by omega))
  -- Pigeonhole on `Fin (U.card + 1) → {x : V // x ∈ U}`.
  have hnot_inj : ¬ Function.Injective (fun i : Fin (U.card + 1) => walk i.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, heq, hne_ij⟩ := hnot_inj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hlt
  · have hcyc := hreach i.val j.val hlt
    rw [congrArg Subtype.val heq] at hcyc
    exact hdag (walk j.val).1 (walk j.val).2 hcyc
  · have hcyc := hreach j.val i.val hlt
    rw [congrArg Subtype.val heq] at hcyc
    exact hdag (walk j.val).1 (walk j.val).2 hcyc

/-- Exact characterization of finite induced DAGs via topological orderings `f : V → ℕ`. -/
theorem isInducedDAG_iff_exists_topoOrder {D : Digraph V} {U : Finset V} :
    IsInducedDAG D U ↔ ∃ f : V → ℕ, ∀ u v, DirStep D U u v → f u < f v := by
  constructor
  · intro hdag
    suffices h : ∀ k : ℕ, ∀ U : Finset V, U.card = k → IsInducedDAG D U →
        ∃ f : V → ℕ, ∀ u v, DirStep D U u v → f u < f v from h U.card U rfl hdag
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U hcard hdag
      by_cases hU : U = ∅
      · subst hU
        exact ⟨fun _ => 0, fun _ _ hs => False.elim (notMem_empty _ hs.1)⟩
      obtain ⟨s, hsU, hsrc⟩ := exists_source_of_isInducedDAG hdag (nonempty_iff_ne_empty.2 hU)
      let U' := U.erase s
      have hdag' : IsInducedDAG D U' := fun u hu hr =>
        hdag u (erase_subset s U hu)
          (hr.lift id (fun _ _ h => ⟨erase_subset s U h.1, erase_subset s U h.2.1, h.2.2⟩))
      have hlt : U'.card < k := by rw [← hcard]; exact card_erase_lt_of_mem hsU
      obtain ⟨f', hf'⟩ := ih U'.card hlt U' rfl hdag'
      refine ⟨fun x => if x = s then 0 else f' x + 1, fun u v hs => ?_⟩
      have hvs : v ≠ s := fun h => hsrc u hs.1 (h ▸ hs.2.2)
      by_cases hus : u = s
      · simp [hus, hvs]
      · simp only [hus, hvs, ↓reduceIte]
        have hstep' : DirStep D U' u v :=
          ⟨mem_erase.2 ⟨hus, hs.1⟩, mem_erase.2 ⟨hvs, hs.2.1⟩, hs.2.2⟩
        have := hf' u v hstep'
        omega
  · rintro ⟨f, hf⟩ u _ hcyc
    have hlt : ∀ a b, TransGen (DirStep D U) a b → f a < f b := by
      intro a b hr
      induction hr with
      | single h => exact hf _ _ h
      | tail _ h ih => exact ih.trans (hf _ _ h)
    exact lt_irrefl (f u) (hlt u u hcyc)

/-- Maximum cardinality of an induced DAG in `D`. -/
noncomputable def maxInducedDAG (D : Digraph V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter (IsInducedDAG D)).sup Finset.card

/-- Minimum cardinality of a directed feedback vertex set `F` (such that `univ \ F` induces a
DAG). -/
noncomputable def dfvs (D : Digraph V) : ℕ :=
  Fintype.card V - maxInducedDAG D

theorem card_le_maxInducedDAG {D : Digraph V} {U : Finset V} (h : IsInducedDAG D U) :
    U.card ≤ maxInducedDAG D := by
  classical
  unfold maxInducedDAG
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ U, h⟩)

theorem exists_inducedDAG_eq_maxInducedDAG (D : Digraph V) :
    ∃ U : Finset V, IsInducedDAG D U ∧ U.card = maxInducedDAG D := by
  classical
  let fam := (Finset.univ : Finset (Finset V)).filter (IsInducedDAG D)
  have hne : fam.Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ ∅, fun _ h => False.elim (notMem_empty _ h)⟩⟩
  obtain ⟨U, hU, hmax⟩ := exists_max_image fam Finset.card hne
  refine ⟨U, (mem_filter.1 hU).2, le_antisymm (card_le_maxInducedDAG (mem_filter.1 hU).2) ?_⟩
  unfold maxInducedDAG
  exact Finset.sup_le fun W hW => hmax W hW

end Digraphs

section BipartiteGadget

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices of the bipartite 4-cycle gadget graph for a digraph `D`:
- `botV v` (`a_v`) and `topV v` (`b_v`) for each vertex `v : V`,
- `botA e` (`s_e`) and `topA e` (`t_e`) for each arc `e : D.arcs`. -/
inductive GadgetVert (D : Digraph V) where
  | botV (v : V)
  | topV (v : V)
  | botA (e : D.arcs)
  | topA (e : D.arcs)

/-- Explicit equivalence witnessing `Fintype (GadgetVert D)` of cardinality `2 |V| + 2 |A|`. -/
def gadgetVertEquiv (D : Digraph V) :
    GadgetVert D ≃ (V ⊕ V) ⊕ (D.arcs ⊕ D.arcs) where
  toFun
    | .botV v => Sum.inl (Sum.inl v)
    | .topV v => Sum.inl (Sum.inr v)
    | .botA e => Sum.inr (Sum.inl e)
    | .topA e => Sum.inr (Sum.inr e)
  invFun
    | Sum.inl (Sum.inl v) => .botV v
    | Sum.inl (Sum.inr v) => .topV v
    | Sum.inr (Sum.inl e) => .botA e
    | Sum.inr (Sum.inr e) => .topA e
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (v | v) | (e | e) <;> rfl

instance instDecidableEqGadgetVert (D : Digraph V) : DecidableEq (GadgetVert D) :=
  (gadgetVertEquiv D).decidableEq

instance instFintypeGadgetVert (D : Digraph V) : Fintype (GadgetVert D) :=
  Fintype.ofEquiv _ (gadgetVertEquiv D).symm

theorem card_gadgetVert (D : Digraph V) :
    Fintype.card (GadgetVert D) = 2 * Fintype.card V + 2 * D.arcs.card := by
  rw [Fintype.card_congr (gadgetVertEquiv D), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_coe]
  omega

/-- Bipartition side of a gadget vertex (`false` = bottom, `true` = top). -/
def isTop {D : Digraph V} : GadgetVert D → Bool
  | .botV _ => false
  | .botA _ => false
  | .topV _ => true
  | .topA _ => true

/-- Directed bottom-to-top adjacency relation of the bipartite 4-cycle gadget graph:
- private vertex edge `botV v ~ topV v`;
- cross arc edge `botV u ~ topV v` for `(u, v) ∈ D.arcs`;
- gadget edges `botA e ~ topV v`, `botA e ~ topA e`, and `botV u ~ topA e` for `e = (u, v)`. -/
def gadgetAdjDir (D : Digraph V) : GadgetVert D → GadgetVert D → Prop
  | .botV u, .topV v => u = v ∨ (u, v) ∈ D.arcs
  | .botV u, .topA e => e.1.1 = u
  | .botA e, .topV v => e.1.2 = v
  | .botA e₁, .topA e₂ => e₁ = e₂
  | _, _ => False

/-- The undirected bipartite 4-cycle gadget graph `gadgetGraph D`. -/
def gadgetGraph (D : Digraph V) : SimpleGraph (GadgetVert D) where
  Adj x y := gadgetAdjDir D x y ∨ gadgetAdjDir D y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by cases x <;> simp [gadgetAdjDir] at h⟩

omit [Fintype V] in
/-- `gadgetGraph D` is bipartite with bipartition `isTop`. -/
theorem gadgetGraph_bipartite (D : Digraph V) {x y : GadgetVert D}
    (h : (gadgetGraph D).Adj x y) : isTop x ≠ isTop y := by
  cases x <;> cases y <;> simp [gadgetGraph, gadgetAdjDir, isTop] at h ⊢

/-- **Upper Bound**: every uniquely restricted matching of `gadgetGraph D` has cardinality at
most `D.arcs.card + maxInducedDAG D`. -/
theorem card_urm_gadgetGraph_le (D : Digraph V) {M : Finset (Sym2 (GadgetVert D))}
    (hurm : IsUniquelyRestricted (gadgetGraph D) M) :
    M.card ≤ D.arcs.card + maxInducedDAG D := by
  classical
  obtain ⟨r, _, hcert⟩ := exists_rankCert_of_isUniquelyRestricted hurm
  let U : Finset V := Finset.univ.filter fun v => s(GadgetVert.botV v, GadgetVert.topV v) ∈ M
  -- Claim 1: `U` induces a DAG in `D`.
  have hU_dag : IsInducedDAG D U := by
    intro v hvU hcyc
    -- Collect vertices on a directed cycle from `v` to `v` via `TransGen`:
    -- first prove every `TransGen` path in `D[U]` yields a `ReachAt` path in `G[satVerts M]`.
    have hsat_U : ∀ u ∈ U,
        GadgetVert.botV u ∈ satVerts M ∧ GadgetVert.topV u ∈ satVerts M ∧
        r (GadgetVert.botV u) = r (GadgetVert.topV u) := by
      intro u hu
      have hm : s(GadgetVert.botV u, GadgetVert.topV u) ∈ M := (mem_filter.1 hu).2
      exact ⟨mem_satVerts.2 ⟨_, hm, by simp⟩, mem_satVerts.2 ⟨_, hm, by simp⟩,
        hcert.2.1 _ _ hm⟩
    -- Pick a minimum-rank vertex along a directed cycle in `D[U]`.
    -- Any vertex `w ∈ U` reachable from `v` and reaching `v` lies on a cycle;
    -- minimize `r (botV w)`.
    let cycSet : Finset V :=
      U.filter fun w => (w = v ∨ TransGen (DirStep D U) v w) ∧
        (w = v ∨ TransGen (DirStep D U) w v)
    have hne : cycSet.Nonempty := ⟨v, mem_filter.2 ⟨hvU, Or.inl rfl, Or.inl rfl⟩⟩
    obtain ⟨w, hw_mem, hw_min⟩ := exists_min_image cycSet (fun x => r (GadgetVert.botV x)) hne
    have hwU : w ∈ U := (mem_filter.1 hw_mem).1
    have hwM : s(GadgetVert.botV w, GadgetVert.topV w) ∈ M := (mem_filter.1 hwU).2
    have hww_cyc : TransGen (DirStep D U) w w := by
      rcases (mem_filter.1 hw_mem).2 with ⟨rfl | hvw, h2 | hwv⟩
      · exact hcyc
      · exact hwv
      · subst h2; exact hvw
      · exact hwv.trans (hcyc.trans hvw)
    -- Every vertex `z` reachable from `w` on `hww_cyc` lies in `cycSet`, hence has
    -- `r (botV w) ≤ r (botV z)`. Convert any `TransGen (DirStep D U) w b` with `b` reaching `w`
    -- into `ReachAt G (E \ {s(botV w, topV w)}) (satVerts M) r (r (botV w)) (botV w) (topV b)`.
    have hpath : ∀ b,
        TransGen (DirStep D U) w b →
        (b = w ∨ TransGen (DirStep D U) b w) →
        ReachAt (gadgetGraph D)
          ((gadgetGraph D).edgeSet \ {s(GadgetVert.botV w, GadgetVert.topV w)})
          (satVerts M) r (r (GadgetVert.botV w))
          (GadgetVert.botV w) (GadgetVert.topV b) := by
      intro b hwb
      induction hwb with
      | @single y hwy =>
        intro hy
        have hyC : y ∈ cycSet := by
          refine mem_filter.2 ⟨hwy.2.1, ?_, ?_⟩
          · rcases (mem_filter.1 hw_mem).2.1 with rfl | hvw
            · exact Or.inr (.single hwy)
            · exact Or.inr (hvw.trans (.single hwy))
          · rcases hy with rfl | hyw
            · exact (mem_filter.1 hw_mem).2.2
            · rcases (mem_filter.1 hw_mem).2.2 with rfl | hwv
              · exact Or.inr hyw
              · exact Or.inr (hyw.trans hwv)
        have hwy_ne : w ≠ y := D.loopless (w, y) hwy.2.2
        have hcross_ne : (s(GadgetVert.botV w, GadgetVert.topV y) : Sym2 (GadgetVert D)) ≠
            s(GadgetVert.botV w, GadgetVert.topV w) := by
          intro eq
          rcases Sym2.eq_iff.1 eq with ⟨_, h2⟩ | ⟨h1, _⟩
          · cases h2; exact hwy_ne rfl
          · cases h1
        have hadj : (gadgetGraph D).Adj (GadgetVert.botV w) (GadgetVert.topV y) :=
          Or.inl (Or.inr hwy.2.2)
        have ⟨hwB, _, _⟩ := hsat_U w hwU
        have ⟨_, hyT, hyr⟩ := hsat_U y hwy.2.1
        exact .single ⟨hwB, hyT, ⟨(gadgetGraph D).mem_edgeSet.2 hadj, hcross_ne⟩, hadj,
          le_rfl, hyr ▸ hw_min y hyC⟩
      | @tail y z hwy hyz ih =>
        intro hz
        have hyw : TransGen (DirStep D U) y w := by
          rcases hz with rfl | hzw
          · exact .single hyz
          · exact (TransGen.single hyz).trans hzw
        have hyC : y ∈ cycSet := by
          refine mem_filter.2 ⟨hyz.1, ?_, ?_⟩
          · rcases (mem_filter.1 hw_mem).2.1 with rfl | hvw
            · exact Or.inr hwy
            · exact Or.inr (hvw.trans hwy)
          · rcases (mem_filter.1 hw_mem).2.2 with rfl | hwv
            · exact Or.inr hyw
            · exact Or.inr (hyw.trans hwv)
        have hzC : z ∈ cycSet := by
          refine mem_filter.2 ⟨hyz.2.1, ?_, ?_⟩
          · rcases (mem_filter.1 hw_mem).2.1 with rfl | hvw
            · exact Or.inr (hwy.tail hyz)
            · exact Or.inr (hvw.trans (hwy.tail hyz))
          · rcases hz with rfl | hzw
            · exact (mem_filter.1 hw_mem).2.2
            · rcases (mem_filter.1 hw_mem).2.2 with rfl | hwv
              · exact Or.inr hzw
              · exact Or.inr (hzw.trans hwv)
        have h1 := ih (Or.inr hyw)
        by_cases hyw_eq : y = w
        · exact False.elim (hcert.2.2 _ _ hwM (by subst hyw_eq; exact h1))
        · have hyM_ne : (s(GadgetVert.topV y, GadgetVert.botV y) : Sym2 (GadgetVert D)) ≠
              s(GadgetVert.botV w, GadgetVert.topV w) := by
            intro eq
            rcases Sym2.eq_iff.1 eq with ⟨h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · cases h1; exact hyw_eq rfl
          have hadj_y : (gadgetGraph D).Adj (GadgetVert.topV y) (GadgetVert.botV y) :=
            Or.inr (Or.inl rfl)
          have ⟨hyB, hyT, hyr⟩ := hsat_U y hyz.1
          have hstep_y : ReachAt (gadgetGraph D)
              ((gadgetGraph D).edgeSet \ {s(GadgetVert.botV w, GadgetVert.topV w)})
              (satVerts M) r (r (GadgetVert.botV w))
              (GadgetVert.topV y) (GadgetVert.botV y) :=
            .single ⟨hyT, hyB, ⟨(gadgetGraph D).mem_edgeSet.2 hadj_y, hyM_ne⟩, hadj_y,
              hyr ▸ hw_min y hyC, hw_min y hyC⟩
          have hyz_ne : y ≠ z := D.loopless (y, z) hyz.2.2
          have hcross_ne : (s(GadgetVert.botV y, GadgetVert.topV z) : Sym2 (GadgetVert D)) ≠
              s(GadgetVert.botV w, GadgetVert.topV w) := by
            intro eq
            rcases Sym2.eq_iff.1 eq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1; cases h2; exact hyz_ne rfl
            · cases h1
          have hadj_yz : (gadgetGraph D).Adj (GadgetVert.botV y) (GadgetVert.topV z) :=
            Or.inl (Or.inr hyz.2.2)
          have ⟨_, hzT, hzr⟩ := hsat_U z hyz.2.1
          have hstep_yz : ReachAt (gadgetGraph D)
              ((gadgetGraph D).edgeSet \ {s(GadgetVert.botV w, GadgetVert.topV w)})
              (satVerts M) r (r (GadgetVert.botV w))
              (GadgetVert.botV y) (GadgetVert.topV z) :=
            .single ⟨hyB, hzT, ⟨(gadgetGraph D).mem_edgeSet.2 hadj_yz, hcross_ne⟩, hadj_yz,
              hw_min y hyC, hzr ▸ hw_min z hzC⟩
          exact (h1.trans hstep_y).trans hstep_yz
    exact hcert.2.2 _ _ hwM (hpath w hww_cyc (Or.inl rfl))
  -- Claim 2: non-private edges of `M` inject into `D.arcs`.
  let priv : Finset (Sym2 (GadgetVert D)) :=
    U.image fun v => s(GadgetVert.botV v, GadgetVert.topV v)
  have hpriv_sub : priv ⊆ M := by
    intro e he
    obtain ⟨v, hvU, rfl⟩ := mem_image.1 he
    exact (mem_filter.1 hvU).2
  have hpriv_card : priv.card = U.card := by
    refine card_image_of_injective U fun a b hab => ?_
    rcases Sym2.eq_iff.1 hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1; rfl
    · cases h1
  let nonPriv := M \ priv
  have hM_card : M.card = nonPriv.card + U.card := by
    rw [← hpriv_card, ← card_sdiff_add_card_eq_card hpriv_sub]
  -- Map each non-private edge `e ∈ nonPriv` to its unique gadget arc `a : D.arcs`.
  have hex_arc : ∀ e ∈ nonPriv, ∃ a : D.arcs,
      e = s(GadgetVert.botV a.1.1, GadgetVert.topV a.1.2) ∨
      e = s(GadgetVert.botA a, GadgetVert.topV a.1.2) ∨
      e = s(GadgetVert.botA a, GadgetVert.topA a) ∨
      e = s(GadgetVert.botV a.1.1, GadgetVert.topA a) := by
    intro e he
    have heM : e ∈ M := (mem_sdiff.1 he).1
    have heNP : e ∉ priv := (mem_sdiff.1 he).2
    have hadj : e ∈ (gadgetGraph D).edgeSet := hcert.1.1 e heM
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : (gadgetGraph D).Adj x y := hadj
      have hcases : ∀ p q, gadgetAdjDir D p q → s(p, q) ∈ M → s(p, q) ∉ priv →
          ∃ a : D.arcs,
            s(p, q) = s(GadgetVert.botV a.1.1, GadgetVert.topV a.1.2) ∨
            s(p, q) = s(GadgetVert.botA a, GadgetVert.topV a.1.2) ∨
            s(p, q) = s(GadgetVert.botA a, GadgetVert.topA a) ∨
            s(p, q) = s(GadgetVert.botV a.1.1, GadgetVert.topA a) := by
        intro p q hpq hM' hNP'
        cases p with
        | botV u =>
          cases q with
          | topV v =>
            rcases hpq with rfl | harc
            · exact False.elim (hNP' (mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, hM'⟩, rfl⟩))
            · exact ⟨⟨(u, v), harc⟩, Or.inl rfl⟩
          | topA a =>
            dsimp [gadgetAdjDir] at hpq
            subst hpq
            exact ⟨a, Or.inr (Or.inr (Or.inr rfl))⟩
          | botV _ => simp [gadgetAdjDir] at hpq
          | botA _ => simp [gadgetAdjDir] at hpq
        | botA a =>
          cases q with
          | topV v =>
            dsimp [gadgetAdjDir] at hpq
            subst hpq
            exact ⟨a, Or.inr (Or.inl rfl)⟩
          | topA a' =>
            dsimp [gadgetAdjDir] at hpq
            subst hpq
            exact ⟨a, Or.inr (Or.inr (Or.inl rfl))⟩
          | botV _ => simp [gadgetAdjDir] at hpq
          | botA _ => simp [gadgetAdjDir] at hpq
        | topV _ => simp [gadgetAdjDir] at hpq
        | topA _ => simp [gadgetAdjDir] at hpq
      rcases hxy with hdir | hdir
      · exact hcases x y hdir heM heNP
      · rw [Sym2.eq_swap] at heM heNP ⊢
        exact hcases y x hdir heM heNP
  -- No two distinct edges of `M` belong to the same gadget 4-cycle `a : D.arcs`.
  have hunique_per_arc : ∀ a : D.arcs, ∀ e₁ ∈ M, ∀ e₂ ∈ M,
      (e₁ = s(GadgetVert.botV a.1.1, GadgetVert.topV a.1.2) ∨
       e₁ = s(GadgetVert.botA a, GadgetVert.topV a.1.2) ∨
       e₁ = s(GadgetVert.botA a, GadgetVert.topA a) ∨
       e₁ = s(GadgetVert.botV a.1.1, GadgetVert.topA a)) →
      (e₂ = s(GadgetVert.botV a.1.1, GadgetVert.topV a.1.2) ∨
       e₂ = s(GadgetVert.botA a, GadgetVert.topV a.1.2) ∨
       e₂ = s(GadgetVert.botA a, GadgetVert.topA a) ∨
       e₂ = s(GadgetVert.botV a.1.1, GadgetVert.topA a)) →
      e₁ = e₂ := by
    intro a e₁ he₁ e₂ he₂ h1 h2
    by_contra hne
    -- Helper: opposite pair `{p ~ q, s ~ t}` in the 4-cycle `(p, q, s, t)` violates `hcert`.
    have hopp : ∀ (p q s t : GadgetVert D),
        p ≠ q → p ≠ s → p ≠ t → q ≠ s → q ≠ t → s ≠ t →
        (gadgetGraph D).Adj p q → (gadgetGraph D).Adj q s →
        (gadgetGraph D).Adj s t → (gadgetGraph D).Adj t p →
        s(p, q) ∈ M → s(s, t) ∈ M → False := by
      intro p q s t hpq hps hpt hqs hqt hst hpqA hqsA hstA htpA hpqM hstM
      have hpS : p ∈ satVerts M := mem_satVerts.2 ⟨_, hpqM, by simp⟩
      have hqS : q ∈ satVerts M := mem_satVerts.2 ⟨_, hpqM, by simp⟩
      have hsS : s ∈ satVerts M := mem_satVerts.2 ⟨_, hstM, by simp⟩
      have htS : t ∈ satVerts M := mem_satVerts.2 ⟨_, hstM, by simp⟩
      have hr_pq : r p = r q := hcert.2.1 p q hpqM
      have hr_st : r s = r t := hcert.2.1 s t hstM
      have hne_pt_pq : s(p, t) ≠ s(p, q) := fun eq => by
        rcases Sym2.eq_iff.1 eq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hqt h.symm
        · exact hpq h
      have hne_ts_pq : s(t, s) ≠ s(p, q) := fun eq => by
        rcases Sym2.eq_iff.1 eq with ⟨h, _⟩ | ⟨_, h⟩
        · exact hpt h.symm
        · exact hps h.symm
      have hne_sq_pq : s(s, q) ≠ s(p, q) := fun eq => by
        rcases Sym2.eq_iff.1 eq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hps h.symm
        · exact hqs h.symm
      have hne_sp_st : s(s, q) ≠ s(s, t) := fun eq => by
        rcases Sym2.eq_iff.1 eq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hqt h
        · exact hst h
      have hne_qp_st : s(q, p) ≠ s(s, t) := fun eq => by
        rcases Sym2.eq_iff.1 eq with ⟨h, _⟩ | ⟨_, h⟩
        · exact hqs h
        · exact hps h
      have hne_pt_st : s(p, t) ≠ s(s, t) := fun eq => by
        rcases Sym2.eq_iff.1 eq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hps h
        · exact hpt h
      rcases le_total (r p) (r s) with hle | hle
      · apply hcert.2.2 p q hpqM
        refine ((ReflTransGen.single
            ⟨hpS, htS, ⟨(gadgetGraph D).mem_edgeSet.2 htpA.symm, hne_pt_pq⟩,
              htpA.symm, le_rfl, hr_st ▸ hle⟩).tail
          ⟨htS, hsS, ⟨(gadgetGraph D).mem_edgeSet.2 hstA.symm, hne_ts_pq⟩,
            hstA.symm, hr_st ▸ hle, hle⟩).tail
          ⟨hsS, hqS, ⟨(gadgetGraph D).mem_edgeSet.2 hqsA.symm, hne_sq_pq⟩,
            hqsA.symm, hle, hr_pq ▸ le_rfl⟩
      · apply hcert.2.2 s t hstM
        refine ((ReflTransGen.single
            ⟨hsS, hqS, ⟨(gadgetGraph D).mem_edgeSet.2 hqsA.symm, hne_sp_st⟩,
              hqsA.symm, le_rfl, hr_pq ▸ hle⟩).tail
          ⟨hqS, hpS, ⟨(gadgetGraph D).mem_edgeSet.2 hpqA.symm, hne_qp_st⟩,
            hpqA.symm, hr_pq ▸ hle, hle⟩).tail
          ⟨hpS, htS, ⟨(gadgetGraph D).mem_edgeSet.2 htpA.symm, hne_pt_st⟩,
            htpA.symm, hle, hr_st ▸ le_rfl⟩
    -- Case split all 4 × 4 pairs: adjacent share a vertex (`hcert.1.2`), opposite trigger `hopp`!
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.topV a.1.2) (by simp) (by simp)
    · exact hopp (GadgetVert.botV a.1.1) (GadgetVert.topV a.1.2)
        (GadgetVert.botA a) (GadgetVert.topA a)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (Or.inl (Or.inr a.2)) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) he₁ he₂
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.botV a.1.1) (by simp) (by simp)
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.topV a.1.2) (by simp) (by simp)
    · exact hne rfl
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.botA a) (by simp) (by simp)
    · exact hopp (GadgetVert.botA a) (GadgetVert.topV a.1.2)
        (GadgetVert.botV a.1.1) (GadgetVert.topA a)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inr (Or.inr a.2)) (Or.inl rfl) (Or.inr rfl) he₁ he₂
    · exact hopp (GadgetVert.botV a.1.1) (GadgetVert.topV a.1.2)
        (GadgetVert.botA a) (GadgetVert.topA a)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (Or.inl (Or.inr a.2)) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) he₂ he₁
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.botA a) (by simp) (by simp)
    · exact hne rfl
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.topA a) (by simp) (by simp)
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.botV a.1.1) (by simp) (by simp)
    · exact hopp (GadgetVert.botA a) (GadgetVert.topV a.1.2)
        (GadgetVert.botV a.1.1) (GadgetVert.topA a)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inr (Or.inr a.2)) (Or.inl rfl) (Or.inr rfl) he₂ he₁
    · exact hcert.1.2 _ he₁ _ he₂ hne (GadgetVert.topA a) (by simp) (by simp)
    · exact hne rfl
  -- Inject `nonPriv` into `D.arcs`.
  let toArc : { e // e ∈ nonPriv } → D.arcs := fun ⟨e, he⟩ => Classical.choose (hex_arc e he)
  have hinj : Function.Injective toArc := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    apply Subtype.ext
    have hs₁ := Classical.choose_spec (hex_arc e₁ he₁)
    have hs₂ := Classical.choose_spec (hex_arc e₂ he₂)
    change Classical.choose (hex_arc e₁ he₁) = Classical.choose (hex_arc e₂ he₂) at heq
    rw [← heq] at hs₂
    exact hunique_per_arc _ e₁ (mem_sdiff.1 he₁).1 e₂ (mem_sdiff.1 he₂).1 hs₁ hs₂
  have hnp_le : nonPriv.card ≤ D.arcs.card := by
    have := Fintype.card_le_of_injective toArc hinj
    simpa only [Fintype.card_coe] using this
  have hU_le : U.card ≤ maxInducedDAG D := card_le_maxInducedDAG hU_dag
  omega

/-- **Lower Bound**: there exists a uniquely restricted matching of `gadgetGraph D` of
cardinality `D.arcs.card + maxInducedDAG D`. -/
theorem exists_urm_gadgetGraph_eq (D : Digraph V) :
    ∃ M : Finset (Sym2 (GadgetVert D)),
      IsUniquelyRestricted (gadgetGraph D) M ∧ M.card = D.arcs.card + maxInducedDAG D := by
  classical
  obtain ⟨U, hU_dag, hU_card⟩ := exists_inducedDAG_eq_maxInducedDAG D
  obtain ⟨f, hf⟩ := isInducedDAG_iff_exists_topoOrder.1 hU_dag
  let M_V : Finset (Sym2 (GadgetVert D)) :=
    U.image fun v => s(GadgetVert.botV v, GadgetVert.topV v)
  let M_A : Finset (Sym2 (GadgetVert D)) :=
    Finset.univ.image fun a : D.arcs => s(GadgetVert.botA a, GadgetVert.topA a)
  let M := M_V ∪ M_A
  have hMV_card : M_V.card = U.card := by
    refine card_image_of_injective U fun a b hab => ?_
    rcases Sym2.eq_iff.1 hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1; rfl
    · cases h1
  have hMA_card : M_A.card = D.arcs.card := by
    have hcard := card_image_of_injective (s := (Finset.univ : Finset D.arcs))
      (f := fun a : D.arcs => s(GadgetVert.botA a, GadgetVert.topA a)) fun a b hab => by
        rcases Sym2.eq_iff.1 hab with ⟨h1, _⟩ | ⟨h1, _⟩
        · cases h1; rfl
        · cases h1
    change (Finset.univ.image fun a : D.arcs => s(GadgetVert.botA a, GadgetVert.topA a)).card = _
    rw [hcard, Finset.card_univ, Fintype.card_coe]
  have hdisj : Disjoint M_V M_A := by
    rw [Finset.disjoint_left]
    intro e heV heA
    obtain ⟨v, _, rfl⟩ := mem_image.1 heV
    obtain ⟨a, _, heq⟩ := mem_image.1 heA
    rcases Sym2.eq_iff.1 heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hM_card : M.card = D.arcs.card + maxInducedDAG D := by
    rw [card_union_of_disjoint hdisj, hMV_card, hMA_card, hU_card, add_comm]
  have hM_match : IsMatching (gadgetGraph D) M := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_union.1 he with heV | heA
      · obtain ⟨v, _, rfl⟩ := mem_image.1 heV
        exact (gadgetGraph D).mem_edgeSet.2 (Or.inl (Or.inl rfl))
      · obtain ⟨a, _, rfl⟩ := mem_image.1 heA
        exact (gadgetGraph D).mem_edgeSet.2 (Or.inl rfl)
    · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
      rcases mem_union.1 he₁ with h1 | h1 <;> rcases mem_union.1 he₂ with h2 | h2
      · obtain ⟨v₁, _, rfl⟩ := mem_image.1 h1
        obtain ⟨v₂, _, rfl⟩ := mem_image.1 h2
        rcases Sym2.mem_iff.1 hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.1 hx₂ with h | h
        · cases h; exact hne rfl
        · cases h
        · cases h
        · cases h; exact hne rfl
      · obtain ⟨v, _, rfl⟩ := mem_image.1 h1
        obtain ⟨a, _, rfl⟩ := mem_image.1 h2
        rcases Sym2.mem_iff.1 hx₁ with rfl | rfl <;>
          rcases Sym2.mem_iff.1 hx₂ with h | h <;> cases h
      · obtain ⟨a, _, rfl⟩ := mem_image.1 h1
        obtain ⟨v, _, rfl⟩ := mem_image.1 h2
        rcases Sym2.mem_iff.1 hx₁ with rfl | rfl <;>
          rcases Sym2.mem_iff.1 hx₂ with h | h <;> cases h
      · obtain ⟨a₁, _, rfl⟩ := mem_image.1 h1
        obtain ⟨a₂, _, rfl⟩ := mem_image.1 h2
        rcases Sym2.mem_iff.1 hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.1 hx₂ with h | h
        · cases h; exact hne rfl
        · cases h
        · cases h
        · cases h; exact hne rfl
  -- Explicit bottleneck rank certificate `r` making one endpoint of every matched edge isolated
  -- at its own rank threshold!
  let r : GadgetVert D → ℚ := fun
    | .botV v => (2 * f v + 1 : ℚ)
    | .topV v => (2 * f v + 1 : ℚ)
    | .botA a => if a.1.1 ∈ U ∧ a.1.2 ∈ U then (2 * f a.1.1 + 2 : ℚ) else 0
    | .topA a => if a.1.1 ∈ U ∧ a.1.2 ∈ U then (2 * f a.1.1 + 2 : ℚ) else 0
  have hsat_botV : ∀ v : V, GadgetVert.botV v ∈ satVerts M ↔ v ∈ U := by
    intro v
    simp only [M, M_V, M_A, mem_satVerts, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨w, hwU, rfl⟩ | ⟨a, rfl⟩, hmem⟩
      · rcases Sym2.mem_iff.1 hmem with h | h
        · cases h; exact hwU
        · cases h
      · rcases Sym2.mem_iff.1 hmem with h | h <;> cases h
    · intro hvU
      exact ⟨s(GadgetVert.botV v, GadgetVert.topV v), Or.inl ⟨v, hvU, rfl⟩, by simp⟩
  have hsat_topV : ∀ v : V, GadgetVert.topV v ∈ satVerts M ↔ v ∈ U := by
    intro v
    simp only [M, M_V, M_A, mem_satVerts, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨w, hwU, rfl⟩ | ⟨a, rfl⟩, hmem⟩
      · rcases Sym2.mem_iff.1 hmem with h | h
        · cases h
        · cases h; exact hwU
      · rcases Sym2.mem_iff.1 hmem with h | h <;> cases h
    · intro hvU
      exact ⟨s(GadgetVert.botV v, GadgetVert.topV v), Or.inl ⟨v, hvU, rfl⟩, by simp⟩
  -- Helper: if `z` has no outgoing `ReachStep` in `G - e` at threshold `τ`, then no nontrivial
  -- `ReachAt` reaches `z` from `x ≠ z`.
  have hno_step : ∀ {e : Sym2 (GadgetVert D)} {τ : ℚ} {x z : GadgetVert D},
      x ≠ z →
      (∀ y, ¬ ReachStep (gadgetGraph D) ((gadgetGraph D).edgeSet \ {e}) (satVerts M) r τ y z) →
      ¬ ReachAt (gadgetGraph D) ((gadgetGraph D).edgeSet \ {e}) (satVerts M) r τ x z := by
    intro e τ x z hxz hnone hr
    cases hr with
    | refl => exact hxz rfl
    | tail _ hs => exact hnone _ hs
  have hcert : IsRankCert (gadgetGraph D) M r := by
    refine ⟨hM_match, ?_, ?_⟩
    · intro x y hxy
      rcases mem_union.1 hxy with hV | hA
      · obtain ⟨v, _, heq⟩ := mem_image.1 hV
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · obtain ⟨a, _, heq⟩ := mem_image.1 hA
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro x y hxy hreach
      rcases mem_union.1 hxy with hV | hA
      · obtain ⟨v, hvU, heq⟩ := mem_image.1 hV
        -- Either way, `ReachAt.symm` gives a path ending at `topV v`,
        -- which has no valid incident step!
        have hreach_top : ReachAt (gadgetGraph D)
            ((gadgetGraph D).edgeSet \ {s(GadgetVert.botV v, GadgetVert.topV v)})
            (satVerts M) r (2 * f v + 1 : ℚ) (GadgetVert.botV v) (GadgetVert.topV v) := by
          rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach
          · rw [Sym2.eq_swap] at hreach
            exact hreach.symm
        apply hno_step (by simp : GadgetVert.botV v ≠ GadgetVert.topV v) _ hreach_top
        intro z hz
        rcases hz with ⟨hzS, _, ⟨_, hne_e⟩, hadj, hrz, _⟩
        cases z with
        | botV u =>
          rcases hadj with (rfl | harc) | hbot
          · exact hne_e rfl
          · have huU : u ∈ U := (hsat_botV u).1 hzS
            have hlt : f u < f v := hf u v ⟨huU, hvU, harc⟩
            have hltQ : (f u : ℚ) < (f v : ℚ) := by exact_mod_cast hlt
            dsimp only [r] at hrz; linarith
          · simp [gadgetAdjDir] at hbot
        | botA a =>
          rcases hadj with hav | hbot
          · dsimp only [gadgetAdjDir] at hav
            dsimp only [r] at hrz
            split_ifs at hrz with hboth
            · have hlt : f a.1.1 < f v := hf a.1.1 v ⟨hboth.1, hvU, hav ▸ a.2⟩
              have hltQ : (f a.1.1 : ℚ) + 1 ≤ (f v : ℚ) := by exact_mod_cast hlt
              linarith
            · have : (0 : ℚ) ≤ (f v : ℚ) := Nat.cast_nonneg _
              linarith
          · simp [gadgetAdjDir] at hbot
        | topV _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
        | topA _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
      · obtain ⟨a, _, heq⟩ := mem_image.1 hA
        have hreach_top : ReachAt (gadgetGraph D)
            ((gadgetGraph D).edgeSet \ {s(GadgetVert.botA a, GadgetVert.topA a)})
            (satVerts M) r (r (GadgetVert.botA a)) (GadgetVert.botA a) (GadgetVert.topA a) := by
          rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach
          · rw [Sym2.eq_swap] at hreach
            exact hreach.symm
        by_cases huU : a.1.1 ∈ U
        · by_cases hvU : a.1.2 ∈ U
          · -- `u, v ∈ U`: `topA a` has only neighbor `botV u` in `G - e`, of strictly lower rank!
            apply hno_step (by simp : GadgetVert.botA a ≠ GadgetVert.topA a) _ hreach_top
            intro z hz
            rcases hz with ⟨_, _, ⟨_, hne_e⟩, hadj, hrz, _⟩
            cases z with
            | botV u =>
              rcases hadj with hau | hbot
              · dsimp only [gadgetAdjDir] at hau
                dsimp only [r] at hrz
                split_ifs at hrz with hboth
                · rw [hau] at hrz; linarith
                · exact hboth ⟨huU, hvU⟩
              · simp [gadgetAdjDir] at hbot
            | botA a' =>
              rcases hadj with haa | hbot
              · dsimp only [gadgetAdjDir] at haa; subst haa; exact hne_e rfl
              · simp [gadgetAdjDir] at hbot
            | topV _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
            | topA _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
          · -- `v ∉ U`: `botA a` has NO neighbor in `satVerts M` other than `topA a`!
            apply hno_step (by simp : GadgetVert.topA a ≠ GadgetVert.botA a) _ hreach_top.symm
            intro z hz
            rcases hz with ⟨hzS, _, ⟨_, hne_e⟩, hadj, _, _⟩
            cases z with
            | topV v =>
              rcases hadj with hbot | hav
              · simp [gadgetAdjDir] at hbot
              · dsimp only [gadgetAdjDir] at hav
                exact hvU (hav ▸ (hsat_topV v).1 hzS)
            | topA a' =>
              rcases hadj with hbot | haa
              · simp [gadgetAdjDir] at hbot
              · dsimp only [gadgetAdjDir] at haa; subst haa
                exact hne_e Sym2.eq_swap
            | botV _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
            | botA _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
        · -- `u ∉ U`: `topA a` has NO neighbor in `satVerts M` other than `botA a`!
          apply hno_step (by simp : GadgetVert.botA a ≠ GadgetVert.topA a) _ hreach_top
          intro z hz
          rcases hz with ⟨hzS, _, ⟨_, hne_e⟩, hadj, _, _⟩
          cases z with
          | botV u =>
            rcases hadj with hau | hbot
            · dsimp only [gadgetAdjDir] at hau
              exact huU (hau ▸ (hsat_botV u).1 hzS)
            · simp [gadgetAdjDir] at hbot
          | botA a' =>
            rcases hadj with haa | hbot
            · dsimp only [gadgetAdjDir] at haa; subst haa; exact hne_e rfl
            · simp [gadgetAdjDir] at hbot
          | topV _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
          | topA _ => rcases hadj with h1 | h1 <;> simp [gadgetAdjDir] at h1
  exact ⟨M, isUniquelyRestricted_of_rankCert hcert, hM_card⟩

/-- **Exact DFVS-to-Bipartite-URM Optimality Transfer**: for every finite loopless digraph `D`,
`maxCardURM (gadgetGraph D) = D.arcs.card + maxInducedDAG D`. -/
theorem maxCardURM_gadgetGraph_eq (D : Digraph V) :
    maxCardURM (gadgetGraph D) = D.arcs.card + maxInducedDAG D := by
  apply le_antisymm
  · obtain ⟨M, hurm, hM⟩ := exists_urm_eq_maxWeightURM (gadgetGraph D) (fun _ => 1)
    have hcard : M.card = maxCardURM (gadgetGraph D) := by
      simpa [maxCardURM, matchWeight] using hM
    rw [← hcard]
    exact card_urm_gadgetGraph_le D hurm
  · obtain ⟨M, hurm, hM⟩ := exists_urm_gadgetGraph_eq D
    have hle := matchWeight_le_maxWeightURM (w := fun _ => 1) hurm
    simpa [maxCardURM, matchWeight, hM] using hle

/-- Equivalent DFVS form: `maxCardURM (gadgetGraph D) + dfvs D = D.arcs.card + Fintype.card V`. -/
theorem maxCardURM_gadgetGraph_add_dfvs (D : Digraph V) :
    maxCardURM (gadgetGraph D) + dfvs D = D.arcs.card + Fintype.card V := by
  have hle : maxInducedDAG D ≤ Fintype.card V := by
    obtain ⟨U, _, hU⟩ := exists_inducedDAG_eq_maxInducedDAG D
    rw [← hU]
    exact card_le_univ U
  rw [maxCardURM_gadgetGraph_eq, dfvs]
  omega

end BipartiteGadget

section TreewidthLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standard undirected tree decomposition of a graph `G` indexed by a finite tree `T`
(a connected acyclic graph on node type `I`). -/
structure TreeDecomp (G : SimpleGraph V) (I : Type*) [DecidableEq I] where
  tree : SimpleGraph I
  tree_acyclic : tree.IsAcyclic
  bag : I → Finset V
  cover_vert : ∀ v : V, ∃ i : I, v ∈ bag i
  cover_edge : ∀ {u v : V}, G.Adj u v → ∃ i : I, u ∈ bag i ∧ v ∈ bag i
  running_inter : ∀ {i j k : I} (p : tree.Walk i k), p.IsPath → j ∈ p.support →
    bag i ∩ bag k ⊆ bag j

/-- Underlying undirected simple graph of a loopless digraph `D`. -/
def Digraph.underlying (D : Digraph V) : SimpleGraph V where
  Adj u v := (u, v) ∈ D.arcs ∨ (v, u) ∈ D.arcs
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => D.loopless _ h1 rfl) (fun h2 => D.loopless _ h2 rfl)⟩

/-- Node type for the lifted tree decomposition of `gadgetGraph D`:
- `orig i` for each original bag `i : I`,
- `arcMid a` (`{a_u, b_v, t_a}`) and `arcLeaf a` (`{b_v, t_a, s_a}`) attached to an original bag
  containing `{u, v}` for each arc `a = (u, v) : D.arcs`. -/
inductive LiftedNode (I : Type*) (D : Digraph V) where
  | orig (i : I)
  | arcMid (a : D.arcs)
  | arcLeaf (a : D.arcs)

/-- Explicit equivalence giving `DecidableEq` on `LiftedNode I D`. -/
def liftedNodeEquiv (I : Type*) (D : Digraph V) :
    LiftedNode I D ≃ I ⊕ (D.arcs ⊕ D.arcs) where
  toFun
    | .orig i => Sum.inl i
    | .arcMid a => Sum.inr (Sum.inl a)
    | .arcLeaf a => Sum.inr (Sum.inr a)
  invFun
    | Sum.inl i => .orig i
    | Sum.inr (Sum.inl a) => .arcMid a
    | Sum.inr (Sum.inr a) => .arcLeaf a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | (a | a) <;> rfl

instance instDecidableEqLiftedNode {I : Type*} [DecidableEq I] (D : Digraph V) :
    DecidableEq (LiftedNode I D) :=
  (liftedNodeEquiv I D).decidableEq

/-- Lifted bags for `gadgetGraph D` from a tree decomposition `td` of `D.underlying`. -/
def liftedBag {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) : LiftedNode I D → Finset (GadgetVert D)
  | .orig i => (td.bag i).image GadgetVert.botV ∪ (td.bag i).image GadgetVert.topV
  | .arcMid a => {GadgetVert.botV a.1.1, GadgetVert.topV a.1.2, GadgetVert.topA a}
  | .arcLeaf a => {GadgetVert.topV a.1.2, GadgetVert.topA a, GadgetVert.botA a}

omit [Fintype V] in
/-- **Treewidth Lifting Bound**: if every bag of `td` has size at most `t + 1` (width `≤ t`),
then every lifted bag of `gadgetGraph D` has size at most `max (2 * t + 1) 2 + 1`, and every
vertex and edge of `gadgetGraph D` is covered by a lifted bag. -/
theorem gadgetTreeDecomp_width_le {I : Type*} [DecidableEq I] {D : Digraph V} {t : ℕ}
    (td : TreeDecomp D.underlying I) (hwidth : ∀ i : I, (td.bag i).card ≤ t + 1) :
    (∀ x : LiftedNode I D, (liftedBag td x).card ≤ max (2 * t + 1) 2 + 1) ∧
    (∀ v : GadgetVert D, ∃ x : LiftedNode I D, v ∈ liftedBag td x) ∧
    (∀ u v : GadgetVert D, (gadgetGraph D).Adj u v →
      ∃ x : LiftedNode I D, u ∈ liftedBag td x ∧ v ∈ liftedBag td x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x with
    | orig i =>
      dsimp only [liftedBag]
      have h1 := card_union_le ((td.bag i).image (GadgetVert.botV (D := D)))
        ((td.bag i).image (GadgetVert.topV (D := D)))
      have h2 := card_image_le (s := td.bag i) (f := GadgetVert.botV (D := D))
      have h3 := card_image_le (s := td.bag i) (f := GadgetVert.topV (D := D))
      have hi := hwidth i
      omega
    | arcMid a =>
      dsimp only [liftedBag]
      have h1 : ({GadgetVert.botV a.1.1, GadgetVert.topV a.1.2, GadgetVert.topA a} :
          Finset (GadgetVert D)).card ≤ 3 := by
        exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
          (by simp)) 1)
      omega
    | arcLeaf a =>
      dsimp only [liftedBag]
      have h1 : ({GadgetVert.topV a.1.2, GadgetVert.topA a, GadgetVert.botA a} :
          Finset (GadgetVert D)).card ≤ 3 := by
        exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
          (by simp)) 1)
      omega
  · intro v
    cases v with
    | botV u =>
      obtain ⟨i, hi⟩ := td.cover_vert u
      exact ⟨.orig i, mem_union_left _ (mem_image_of_mem _ hi)⟩
    | topV u =>
      obtain ⟨i, hi⟩ := td.cover_vert u
      exact ⟨.orig i, mem_union_right _ (mem_image_of_mem _ hi)⟩
    | botA a => exact ⟨.arcLeaf a, by simp [liftedBag]⟩
    | topA a => exact ⟨.arcMid a, by simp [liftedBag]⟩
  · intro u v huv
    have hdir : ∀ p q, gadgetAdjDir D p q →
        ∃ x : LiftedNode I D, p ∈ liftedBag td x ∧ q ∈ liftedBag td x := by
      intro p q hpq
      cases p with
      | botV a =>
        cases q with
        | topV b =>
          rcases hpq with rfl | harc
          · obtain ⟨i, hi⟩ := td.cover_vert a
            exact ⟨.orig i, mem_union_left _ (mem_image_of_mem _ hi),
              mem_union_right _ (mem_image_of_mem _ hi)⟩
          · exact ⟨.arcMid ⟨(a, b), harc⟩, by simp [liftedBag], by simp [liftedBag]⟩
        | topA e =>
          dsimp [gadgetAdjDir] at hpq; subst hpq
          exact ⟨.arcMid e, by simp [liftedBag], by simp [liftedBag]⟩
        | botV _ => simp [gadgetAdjDir] at hpq
        | botA _ => simp [gadgetAdjDir] at hpq
      | botA e =>
        cases q with
        | topV b =>
          dsimp [gadgetAdjDir] at hpq; subst hpq
          exact ⟨.arcLeaf e, by simp [liftedBag], by simp [liftedBag]⟩
        | topA e' =>
          dsimp [gadgetAdjDir] at hpq; subst hpq
          exact ⟨.arcLeaf e, by simp [liftedBag], by simp [liftedBag]⟩
        | botV _ => simp [gadgetAdjDir] at hpq
        | botA _ => simp [gadgetAdjDir] at hpq
      | topV _ => simp [gadgetAdjDir] at hpq
      | topA _ => simp [gadgetAdjDir] at hpq
    rcases huv with h | h
    · exact hdir u v h
    · obtain ⟨x, hx1, hx2⟩ := hdir v u h
      exact ⟨x, hx2, hx1⟩

/-- Chosen host bag in `td` containing both endpoints of arc `a`. -/
noncomputable def liftedHost {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) (a : D.arcs) : I :=
  Classical.choose (td.cover_edge (Or.inl a.2 : D.underlying.Adj a.1.1 a.1.2))

omit [Fintype V] in
private lemma liftedHost_spec {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) (a : D.arcs) :
    a.1.1 ∈ td.bag (liftedHost td a) ∧ a.1.2 ∈ td.bag (liftedHost td a) :=
  Classical.choose_spec (td.cover_edge (Or.inl a.2 : D.underlying.Adj a.1.1 a.1.2))

/-- Tree structure on `LiftedNode I D`: original tree `td.tree` with a two-edge pendant hair
`orig (liftedHost td a) — arcMid a — arcLeaf a` attached for each arc `a`. -/
def liftedTree {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) : SimpleGraph (LiftedNode I D) where
  Adj x y := match x, y with
    | .orig i, .orig j => td.tree.Adj i j
    | .orig i, .arcMid a => i = liftedHost td a
    | .arcMid a, .orig i => i = liftedHost td a
    | .arcMid a, .arcLeaf b => a = b
    | .arcLeaf a, .arcMid b => a = b
    | _, _ => False
  symm := ⟨fun x y h => match x, y with
    | .orig _, .orig _ => td.tree.symm.symm _ _ h
    | .orig _, .arcMid _ => h
    | .arcMid _, .orig _ => h
    | .arcMid _, .arcLeaf _ => h.symm
    | .arcLeaf _, .arcMid _ => h.symm
    | .orig _, .arcLeaf _ => False.elim h
    | .arcMid _, .arcMid _ => False.elim h
    | .arcLeaf _, .orig _ => False.elim h
    | .arcLeaf _, .arcLeaf _ => False.elim h⟩
  loopless := ⟨fun x h => match x with
    | .orig _ => td.tree.ne_of_adj h rfl
    | .arcMid _ => h
    | .arcLeaf _ => h⟩

omit [Fintype V] in
/-- A trail in `liftedTree td` taking its first step from `arcMid a` to `arcLeaf a` must stop
immediately (length 1). -/
private lemma liftedTree_trail_mid_leaf {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) (a : D.arcs) {z : LiftedNode I D}
    {h : (liftedTree td).Adj (.arcMid a) (.arcLeaf a)}
    {q : (liftedTree td).Walk (.arcLeaf a) z}
    (ht : (SimpleGraph.Walk.cons h q).IsTrail) :
    z = .arcLeaf a ∧
      HEq q (SimpleGraph.Walk.nil : (liftedTree td).Walk (.arcLeaf a) (.arcLeaf a)) := by
  cases q with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | @cons _ w _ h₂ r =>
    have hw : w = .arcMid a := by
      cases w with
      | orig _ => simp [liftedTree] at h₂
      | arcLeaf _ => simp [liftedTree] at h₂
      | arcMid b =>
        dsimp [liftedTree] at h₂
        subst h₂; rfl
    subst hw
    have hnd := ht.edges_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
    exact False.elim (hnd.1 (Or.inl Sym2.eq_swap))

omit [Fintype V] in
/-- Structural classification of any trail in `liftedTree td` starting at an original node:
it stays inside `orig _`, optionally ending with one hair step (`arcMid a`) or two hair steps
(`arcMid a → arcLeaf a`) from `orig (liftedHost td a)`. -/
private lemma liftedTree_trail_from_orig {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) :
    ∀ {x z : LiftedNode I D} (p : (liftedTree td).Walk x z), p.IsTrail →
      ∀ i : I, x = .orig i →
      (∃ (k : I), z = .orig k ∧ ∃ q : td.tree.Walk i k,
        q.length = p.length ∧
        q.support.map LiftedNode.orig = p.support ∧
        (p.IsPath → q.IsPath)) ∨
      (∃ (a : D.arcs), z = .arcMid a ∧ ∃ q : td.tree.Walk i (liftedHost td a),
        (∀ y ∈ p.support, y = .arcMid a ∨ ∃ j ∈ q.support, y = .orig j) ∧
        (∀ j ∈ q.support, LiftedNode.orig j ∈ p.support) ∧
        s(LiftedNode.orig (liftedHost td a), LiftedNode.arcMid a) ∈ p.edges ∧
        (p.IsPath → q.IsPath)) ∨
      (∃ (a : D.arcs), z = .arcLeaf a ∧ ∃ q : td.tree.Walk i (liftedHost td a),
        (∀ y ∈ p.support, y = .arcLeaf a ∨ y = .arcMid a ∨ ∃ j ∈ q.support, y = .orig j) ∧
        (∀ j ∈ q.support, LiftedNode.orig j ∈ p.support) ∧
        s(LiftedNode.orig (liftedHost td a), LiftedNode.arcMid a) ∈ p.edges ∧
        (p.IsPath → q.IsPath)) := by
  intro x z p
  induction p with
  | nil =>
    intro _ i hx
    cases hx
    left
    exact ⟨i, rfl, .nil, rfl, rfl, fun _ => SimpleGraph.Walk.IsPath.nil⟩
  | @cons x y z hxy rest ih =>
    intro ht i hx
    subst hx
    cases y with
    | orig j =>
      have hij : td.tree.Adj i j := hxy
      have hrt : rest.IsTrail := SimpleGraph.Walk.IsTrail.of_cons ht
      rcases ih hrt j rfl with
        ⟨k, hz, q, hlen, hsup, hpath⟩ |
        ⟨a, hz, q, hsup, hback, hedge, hpath⟩ |
        ⟨a, hz, q, hsup, hback, hedge, hpath⟩
      · left
        refine ⟨k, hz, .cons hij q, by simp [hlen], by simp [hsup], ?_⟩
        intro hp
        refine SimpleGraph.Walk.IsPath.cons (hpath hp.of_cons) ?_
        intro hiq
        have hi_sup : LiftedNode.orig i ∈ rest.support := by
          rw [← hsup]; exact List.mem_map_of_mem hiq
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hi_sup
      · right; left
        refine ⟨a, hz, .cons hij q, ?_, ?_, List.mem_cons_of_mem _ hedge, ?_⟩
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hwr
          · exact Or.inr ⟨i, SimpleGraph.Walk.start_mem_support _, rfl⟩
          · rcases hsup w hwr with rfl | ⟨m, hm, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, rfl⟩
        · intro m hm
          rcases List.mem_cons.1 hm with rfl | hmq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hback m hmq)
        · intro hp
          refine SimpleGraph.Walk.IsPath.cons (hpath hp.of_cons) ?_
          intro hiq
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hback i hiq)
      · right; right
        refine ⟨a, hz, .cons hij q, ?_, ?_, List.mem_cons_of_mem _ hedge, ?_⟩
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hwr
          · exact Or.inr (Or.inr ⟨i, SimpleGraph.Walk.start_mem_support _, rfl⟩)
          · rcases hsup w hwr with rfl | rfl | ⟨m, hm, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨m, List.mem_cons_of_mem _ hm, rfl⟩)
        · intro m hm
          rcases List.mem_cons.1 hm with rfl | hmq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hback m hmq)
        · intro hp
          refine SimpleGraph.Walk.IsPath.cons (hpath hp.of_cons) ?_
          intro hiq
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hback i hiq)
    | arcMid a =>
      have hi : i = liftedHost td a := hxy
      subst hi
      cases rest with
      | nil =>
        right; left
        refine ⟨a, rfl, .nil, ?_, ?_, List.mem_cons_self, fun _ => SimpleGraph.Walk.IsPath.nil⟩
        · intro w hw
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact Or.inr ⟨liftedHost td a, SimpleGraph.Walk.start_mem_support _, rfl⟩
          · exact Or.inl rfl
        · intro m hm
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hm
          subst hm; exact List.mem_cons_self
      | @cons _ w _ h₂ r =>
        cases w with
        | orig j =>
          have hj : j = liftedHost td a := h₂
          subst hj
          have hnd := ht.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
          exact False.elim (hnd.1 (Or.inl Sym2.eq_swap))
        | arcMid _ => simp [liftedTree] at h₂
        | arcLeaf b =>
          have hab : a = b := h₂
          subst hab
          obtain ⟨hz, hr_nil⟩ :=
            liftedTree_trail_mid_leaf td a (SimpleGraph.Walk.IsTrail.of_cons ht)
          subst hz
          cases eq_of_heq hr_nil
          right; right
          refine ⟨a, rfl, .nil, ?_, ?_, List.mem_cons_self, fun _ => SimpleGraph.Walk.IsPath.nil⟩
          · intro u hu
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact Or.inr (Or.inr ⟨liftedHost td a, SimpleGraph.Walk.start_mem_support _, rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
          · intro m hm
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hm
            subst hm; exact List.mem_cons_self
    | arcLeaf _ => simp [liftedTree] at hxy

omit [Fintype V] in
/-- `liftedTree td` is acyclic whenever `td.tree` is acyclic. -/
theorem liftedTree_acyclic {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) : (liftedTree td).IsAcyclic := by
  intro x c hc
  cases x with
  | orig i =>
    rcases liftedTree_trail_from_orig td c hc.isTrail i rfl with
      ⟨k, hk, q, hlen, hsup, _⟩ | ⟨_, hz, _⟩ | ⟨_, hz, _⟩
    · cases hk
      have hne_nil : q ≠ .nil := by
        intro hq; subst hq
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hlen
      have hsup_tail : q.support.tail.Nodup := by
        have hct := hc.support_nodup
        rw [← hsup, ← List.map_tail] at hct
        exact List.Nodup.of_map LiftedNode.orig hct
      have hed_nd : q.edges.Nodup := by
        have hce := hc.edges_nodup
        have aux : ∀ {a b : I} (w : td.tree.Walk a b)
            (w' : (liftedTree td).Walk (.orig a) (.orig b)),
            w.support.map LiftedNode.orig = w'.support →
            w.edges.map (Sym2.map LiftedNode.orig) = w'.edges := by
          intro a b w
          induction w with
          | nil =>
            intro w' hs
            cases w' with
            | nil => rfl
            | cons _ _ => simp at hs
          | @cons a u b hau w ihw =>
            intro w' hs
            cases w' with
            | nil => simp at hs
            | @cons _ u' _ hau' w' =>
              simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at hs
              have hu_eq : LiftedNode.orig u = u' := by
                cases w <;> cases w' <;>
                  simp only [SimpleGraph.Walk.support_nil, SimpleGraph.Walk.support_cons,
                    List.map_cons, List.cons.injEq] at hs <;>
                  first | rfl | exact hs.2.1
              subst hu_eq
              simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.cons.injEq]
              exact ⟨rfl, ihw w' hs.2⟩
        rw [← aux q c hsup] at hce
        exact List.Nodup.of_map (Sym2.map LiftedNode.orig) hce
      exact td.tree_acyclic q ⟨⟨⟨hed_nd⟩, hne_nil⟩, hsup_tail⟩
    · cases hz
    · cases hz
  | arcMid a =>
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ h₁ rest =>
      cases w with
      | orig i =>
        have hi : i = liftedHost td a := h₁
        subst hi
        have hnd := hc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        rcases liftedTree_trail_from_orig td rest (SimpleGraph.Walk.IsTrail.of_cons hc.isTrail)
            (liftedHost td a) rfl with ⟨_, hz, _⟩ | ⟨a', hz, _, _, _, hedge, _⟩ | ⟨_, hz, _⟩
        · cases hz
        · cases hz
          rw [Sym2.eq_swap] at hnd
          exact hnd.1 hedge
        · cases hz
      | arcLeaf b =>
        have hab : a = b := h₁
        subst hab
        obtain ⟨hz, _⟩ := liftedTree_trail_mid_leaf td a hc.isTrail
        cases hz
      | arcMid _ => simp [liftedTree] at h₁
  | arcLeaf a =>
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ h₁ rest =>
      cases w with
      | orig _ => simp [liftedTree] at h₁
      | arcLeaf _ => simp [liftedTree] at h₁
      | arcMid b =>
        have hab : a = b := h₁
        subst hab
        cases rest with
        | @cons _ w₂ _ h₂ rest₂ =>
          cases w₂ with
          | arcMid _ => simp [liftedTree] at h₂
          | arcLeaf b' =>
            have hab' : a = b' := h₂
            subst hab'
            have hnd := hc.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inl Sym2.eq_swap)
          | orig i =>
            have hi : i = liftedHost td a := h₂
            subst hi
            have hnd := (SimpleGraph.Walk.IsTrail.of_cons hc.isTrail).edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
            rcases liftedTree_trail_from_orig td rest₂
                (SimpleGraph.Walk.IsTrail.of_cons (SimpleGraph.Walk.IsTrail.of_cons hc.isTrail))
                (liftedHost td a) rfl with
              ⟨_, hz, _⟩ | ⟨_, hz, _⟩ | ⟨a', hz, _, _, _, hedge, _⟩
            · cases hz
            · cases hz
            · cases hz
              rw [Sym2.eq_swap] at hnd
              exact hnd.1 hedge

omit [Fintype V] in
private lemma liftedTree_running_inter_from_orig {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) {i : I} {z y : LiftedNode I D}
    (p : (liftedTree td).Walk (.orig i) z) (hp : p.IsPath) (hy : y ∈ p.support) :
    liftedBag td (.orig i) ∩ liftedBag td z ⊆ liftedBag td y := by
  intro v hv
  rcases mem_inter.1 hv with ⟨hvi, hvz⟩
  rcases liftedTree_trail_from_orig td p hp.isTrail i rfl with
    ⟨k, hz, q, _, hsup, hq_path⟩ |
    ⟨a, hz, q, hsup, _, _, hq_path⟩ |
    ⟨a, hz, q, hsup, _, _, hq_path⟩
  · subst hz
    rw [← hsup] at hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    dsimp only [liftedBag] at hvi hvz ⊢
    rcases mem_union.1 hvi with h1 | h1
    · obtain ⟨u, hu1, rfl⟩ := mem_image.1 h1
      rcases mem_union.1 hvz with h2 | h2
      · obtain ⟨u', hu2, heq⟩ := mem_image.1 h2
        cases heq
        exact mem_union_left _ (mem_image_of_mem _
          (td.running_inter q (hq_path hp) hj (mem_inter.2 ⟨hu1, hu2⟩)))
      · obtain ⟨_, _, heq⟩ := mem_image.1 h2; cases heq
    · obtain ⟨u, hu1, rfl⟩ := mem_image.1 h1
      rcases mem_union.1 hvz with h2 | h2
      · obtain ⟨_, _, heq⟩ := mem_image.1 h2; cases heq
      · obtain ⟨u', hu2, heq⟩ := mem_image.1 h2
        cases heq
        exact mem_union_right _ (mem_image_of_mem _
          (td.running_inter q (hq_path hp) hj (mem_inter.2 ⟨hu1, hu2⟩)))
  · subst hz
    rcases hsup y hy with rfl | ⟨j, hj, rfl⟩
    · exact hvz
    · have hhost := liftedHost_spec td a
      dsimp only [liftedBag] at hvi hvz ⊢
      simp only [mem_insert, mem_singleton] at hvz
      rcases hvz with rfl | rfl | rfl
      · rcases mem_union.1 hvi with h1 | h1
        · obtain ⟨u, hu1, heq⟩ := mem_image.1 h1
          cases heq
          exact mem_union_left _ (mem_image_of_mem _
            (td.running_inter q (hq_path hp) hj (mem_inter.2 ⟨hu1, hhost.1⟩)))
        · obtain ⟨_, _, heq⟩ := mem_image.1 h1; cases heq
      · rcases mem_union.1 hvi with h1 | h1
        · obtain ⟨_, _, heq⟩ := mem_image.1 h1; cases heq
        · obtain ⟨u, hu1, heq⟩ := mem_image.1 h1
          cases heq
          exact mem_union_right _ (mem_image_of_mem _
            (td.running_inter q (hq_path hp) hj (mem_inter.2 ⟨hu1, hhost.2⟩)))
      · rcases mem_union.1 hvi with h1 | h1 <;> (obtain ⟨_, _, heq⟩ := mem_image.1 h1; cases heq)
  · subst hz
    rcases hsup y hy with rfl | rfl | ⟨j, hj, rfl⟩
    · exact hvz
    · dsimp only [liftedBag] at hvi hvz ⊢
      simp only [mem_insert, mem_singleton] at hvz ⊢
      rcases hvz with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases mem_union.1 hvi with h1 | h1 <;> (obtain ⟨_, _, heq⟩ := mem_image.1 h1; cases heq)
    · have hhost := liftedHost_spec td a
      dsimp only [liftedBag] at hvi hvz ⊢
      simp only [mem_insert, mem_singleton] at hvz
      rcases hvz with rfl | rfl | rfl
      · rcases mem_union.1 hvi with h1 | h1
        · obtain ⟨_, _, heq⟩ := mem_image.1 h1; cases heq
        · obtain ⟨u, hu1, heq⟩ := mem_image.1 h1
          cases heq
          exact mem_union_right _ (mem_image_of_mem _
            (td.running_inter q (hq_path hp) hj (mem_inter.2 ⟨hu1, hhost.2⟩)))
      · rcases mem_union.1 hvi with h1 | h1 <;> (obtain ⟨_, _, heq⟩ := mem_image.1 h1; cases heq)
      · rcases mem_union.1 hvi with h1 | h1 <;> (obtain ⟨_, _, heq⟩ := mem_image.1 h1; cases heq)

omit [Fintype V] in
/-- Running-intersection property of `liftedTree td` and `liftedBag td`. -/
theorem liftedTree_running_inter {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) {x y z : LiftedNode I D}
    (p : (liftedTree td).Walk x z) (hp : p.IsPath) (hy : y ∈ p.support) :
    liftedBag td x ∩ liftedBag td z ⊆ liftedBag td y := by
  cases x with
  | orig i => exact liftedTree_running_inter_from_orig td p hp hy
  | arcMid a =>
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      subst hy; exact inter_subset_left
    | @cons _ w _ h₁ rest =>
      cases w with
      | arcMid _ => simp [liftedTree] at h₁
      | arcLeaf b =>
        have hab : a = b := h₁
        subst hab
        obtain ⟨hz, hr_nil⟩ := liftedTree_trail_mid_leaf td a hp.isTrail
        subst hz
        cases eq_of_heq hr_nil
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact inter_subset_left
        · exact inter_subset_right
      | orig i =>
        have hi : i = liftedHost td a := h₁
        subst hi
        rcases List.mem_cons.1 hy with rfl | hyr
        · exact inter_subset_left
        · intro v hv
          rcases mem_inter.1 hv with ⟨hvx, hvz⟩
          have hv_orig : v ∈ liftedBag td (.orig (liftedHost td a)) := by
            have hhost := liftedHost_spec td a
            dsimp only [liftedBag] at hvx ⊢
            simp only [mem_insert, mem_singleton] at hvx
            rcases hvx with rfl | rfl | rfl
            · exact mem_union_left _ (mem_image_of_mem _ hhost.1)
            · exact mem_union_right _ (mem_image_of_mem _ hhost.2)
            · -- `v = topA a` only lies in `arcMid a` or `arcLeaf a`, both impossible for `z`.
              have hz_ne_mid : z ≠ .arcMid a := by
                intro heq; subst heq
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 rest.end_mem_support
              have hz_ne_leaf : z ≠ .arcLeaf a := by
                intro heq; subst heq
                rcases liftedTree_trail_from_orig td rest
                    (SimpleGraph.Walk.IsTrail.of_cons hp.isTrail)
                    (liftedHost td a) rfl with
                  ⟨_, hz', _⟩ | ⟨_, hz', _⟩ | ⟨a', hz', _, _, _, hedge, _⟩
                · cases hz'
                · cases hz'
                · cases hz'
                  have hnd := hp.isTrail.edges_nodup
                  simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
                  rw [Sym2.eq_swap] at hnd
                  exact hnd.1 hedge
              cases z with
              | orig j =>
                dsimp only [liftedBag] at hvz
                rcases mem_union.1 hvz with h | h <;>
                  (obtain ⟨_, _, heq⟩ := mem_image.1 h; cases heq)
              | arcMid a' =>
                dsimp only [liftedBag] at hvz
                simp only [mem_insert, mem_singleton] at hvz
                rcases hvz with h | h | h
                · cases h
                · cases h
                · cases h; exact False.elim (hz_ne_mid rfl)
              | arcLeaf a' =>
                dsimp only [liftedBag] at hvz
                simp only [mem_insert, mem_singleton] at hvz
                rcases hvz with h | h | h
                · cases h
                · cases h; exact False.elim (hz_ne_leaf rfl)
                · cases h
          exact liftedTree_running_inter_from_orig td rest hp.of_cons hyr
            (mem_inter.2 ⟨hv_orig, hvz⟩)
  | arcLeaf a =>
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      subst hy; exact inter_subset_left
    | @cons _ w _ h₁ rest =>
      cases w with
      | orig _ => simp [liftedTree] at h₁
      | arcLeaf _ => simp [liftedTree] at h₁
      | arcMid b =>
        have hab : a = b := h₁
        subst hab
        cases rest with
        | nil =>
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact inter_subset_left
          · exact inter_subset_right
        | @cons _ w₂ _ h₂ rest₂ =>
          cases w₂ with
          | arcMid _ => simp [liftedTree] at h₂
          | arcLeaf b' =>
            have hab' : a = b' := h₂
            subst hab'
            have hnd := hp.isTrail.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
            exact False.elim (hnd.1 (Or.inl Sym2.eq_swap))
          | orig i =>
            have hi : i = liftedHost td a := h₂
            subst hi
            have hz_ne_leaf : z ≠ .arcLeaf a := by
              intro heq; subst heq
              have hnd := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inr rest₂.end_mem_support)
            have hz_ne_mid : z ≠ .arcMid a := by
              intro heq; subst heq
              have hnd := hp.of_cons.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 rest₂.end_mem_support
            rcases List.mem_cons.1 hy with rfl | hy1
            · exact inter_subset_left
            · rcases List.mem_cons.1 hy1 with rfl | hy2
              · intro v hv
                rcases mem_inter.1 hv with ⟨hvx, hvz⟩
                dsimp only [liftedBag] at hvx ⊢
                simp only [mem_insert, mem_singleton] at hvx ⊢
                rcases hvx with rfl | rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · cases z with
                  | orig j =>
                    dsimp only [liftedBag] at hvz
                    rcases mem_union.1 hvz with h | h <;>
                      (obtain ⟨_, _, heq⟩ := mem_image.1 h; cases heq)
                  | arcMid a' =>
                    dsimp only [liftedBag] at hvz
                    simp only [mem_insert, mem_singleton] at hvz
                    rcases hvz with h | h | h <;> cases h
                  | arcLeaf a' =>
                    dsimp only [liftedBag] at hvz
                    simp only [mem_insert, mem_singleton] at hvz
                    rcases hvz with h | h | h
                    · cases h
                    · cases h
                    · cases h; exact False.elim (hz_ne_leaf rfl)
              · intro v hv
                rcases mem_inter.1 hv with ⟨hvx, hvz⟩
                have hv_orig : v ∈ liftedBag td (.orig (liftedHost td a)) := by
                  have hhost := liftedHost_spec td a
                  dsimp only [liftedBag] at hvx ⊢
                  simp only [mem_insert, mem_singleton] at hvx
                  rcases hvx with rfl | rfl | rfl
                  · exact mem_union_right _ (mem_image_of_mem _ hhost.2)
                  · cases z with
                    | orig j =>
                      dsimp only [liftedBag] at hvz
                      rcases mem_union.1 hvz with h | h <;>
                        (obtain ⟨_, _, heq⟩ := mem_image.1 h; cases heq)
                    | arcMid a' =>
                      dsimp only [liftedBag] at hvz
                      simp only [mem_insert, mem_singleton] at hvz
                      rcases hvz with h | h | h
                      · cases h
                      · cases h
                      · cases h; exact False.elim (hz_ne_mid rfl)
                    | arcLeaf a' =>
                      dsimp only [liftedBag] at hvz
                      simp only [mem_insert, mem_singleton] at hvz
                      rcases hvz with h | h | h
                      · cases h
                      · cases h; exact False.elim (hz_ne_leaf rfl)
                      · cases h
                  · cases z with
                    | orig j =>
                      dsimp only [liftedBag] at hvz
                      rcases mem_union.1 hvz with h | h <;>
                        (obtain ⟨_, _, heq⟩ := mem_image.1 h; cases heq)
                    | arcMid a' =>
                      dsimp only [liftedBag] at hvz
                      simp only [mem_insert, mem_singleton] at hvz
                      rcases hvz with h | h | h <;> cases h
                    | arcLeaf a' =>
                      dsimp only [liftedBag] at hvz
                      simp only [mem_insert, mem_singleton] at hvz
                      rcases hvz with h | h | h
                      · cases h
                      · cases h
                      · cases h; exact False.elim (hz_ne_leaf rfl)
                exact liftedTree_running_inter_from_orig td rest₂ hp.of_cons.of_cons hy2
                  (mem_inter.2 ⟨hv_orig, hvz⟩)

/-- **Full Lifted Tree Decomposition**: constructs a genuine tree decomposition of
`gadgetGraph D` (acyclic tree, vertex cover, edge cover, running intersection) from any tree
decomposition `td` of `D.underlying`. -/
noncomputable def liftedTreeDecomp {I : Type*} [DecidableEq I] {D : Digraph V}
    (td : TreeDecomp D.underlying I) : TreeDecomp (gadgetGraph D) (LiftedNode I D) where
  tree := liftedTree td
  tree_acyclic := liftedTree_acyclic td
  bag := liftedBag td
  cover_vert v := by
    cases v with
    | botV u =>
      obtain ⟨i, hi⟩ := td.cover_vert u
      exact ⟨.orig i, mem_union_left _ (mem_image_of_mem _ hi)⟩
    | topV u =>
      obtain ⟨i, hi⟩ := td.cover_vert u
      exact ⟨.orig i, mem_union_right _ (mem_image_of_mem _ hi)⟩
    | botA a => exact ⟨.arcLeaf a, by simp [liftedBag]⟩
    | topA a => exact ⟨.arcMid a, by simp [liftedBag]⟩
  cover_edge {u v} huv := by
    have hdir : ∀ p q, gadgetAdjDir D p q →
        ∃ x : LiftedNode I D, p ∈ liftedBag td x ∧ q ∈ liftedBag td x := by
      intro p q hpq
      cases p with
      | botV a =>
        cases q with
        | topV b =>
          rcases hpq with rfl | harc
          · obtain ⟨i, hi⟩ := td.cover_vert a
            exact ⟨.orig i, mem_union_left _ (mem_image_of_mem _ hi),
              mem_union_right _ (mem_image_of_mem _ hi)⟩
          · exact ⟨.arcMid ⟨(a, b), harc⟩, by simp [liftedBag], by simp [liftedBag]⟩
        | topA e =>
          dsimp [gadgetAdjDir] at hpq; subst hpq
          exact ⟨.arcMid e, by simp [liftedBag], by simp [liftedBag]⟩
        | botV _ => simp [gadgetAdjDir] at hpq
        | botA _ => simp [gadgetAdjDir] at hpq
      | botA e =>
        cases q with
        | topV b =>
          dsimp [gadgetAdjDir] at hpq; subst hpq
          exact ⟨.arcLeaf e, by simp [liftedBag], by simp [liftedBag]⟩
        | topA e' =>
          dsimp [gadgetAdjDir] at hpq; subst hpq
          exact ⟨.arcLeaf e, by simp [liftedBag], by simp [liftedBag]⟩
        | botV _ => simp [gadgetAdjDir] at hpq
        | botA _ => simp [gadgetAdjDir] at hpq
      | topV _ => simp [gadgetAdjDir] at hpq
      | topA _ => simp [gadgetAdjDir] at hpq
    rcases huv with h | h
    · exact hdir u v h
    · obtain ⟨x, hx1, hx2⟩ := hdir v u h
      exact ⟨x, hx2, hx1⟩
  running_inter p hp hy := liftedTree_running_inter td p hp hy

omit [Fintype V] in
/-- **Treewidth Bound on `liftedTreeDecomp`**: if `td` has width at most `t`
(bag sizes `≤ t + 1`), then `liftedTreeDecomp td` has width at most `max (2 * t + 1) 2`
(bag sizes `≤ max (2 * t + 1) 2 + 1`). -/
theorem liftedTreeDecomp_width_le {I : Type*} [DecidableEq I] {D : Digraph V} {t : ℕ}
    (td : TreeDecomp D.underlying I) (hwidth : ∀ i : I, (td.bag i).card ≤ t + 1) :
    ∀ x : LiftedNode I D, ((liftedTreeDecomp td).bag x).card ≤ max (2 * t + 1) 2 + 1 :=
  (gadgetTreeDecomp_width_le td hwidth).1

end TreewidthLifting

end URMTreewidth
