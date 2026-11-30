module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import D6.SoundnessC6_D6_Core
public import D6.HairyK5_D6_Core

/-!
# D6.SoundnessC6_D6_Mathlib

Headline pure-Mathlib theorems for `k = 3, Δ = 6` (`C₆`-free `ω(L(G)²) ≤ 20`):
- `strongAdj_of_lineGraph_edist_le_two` & `strongAdj_to_lineGraph_edist_le_two`
- `c6Free_iff_no_isCycle6`
- `c6free_strong_clique_bound_deg6_mathlib` (conditional on `hUNSAT` across `leavesD6List`)
- `hairyK5_d6_sharpness` (unconditional `|C| = 20` lower bound on `H_{3,6}`)
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

/-- `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` implies `StrongAdj G e₁ e₂`. -/
lemma strongAdj_of_lineGraph_edist_le_two
    {V : Type*} (G : SimpleGraph V)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hed : G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    StrongAdj G e₁ e₂ := by
  have hne_top : G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed
  rcases SimpleGraph.exists_walk_of_edist_ne_top hne_top with ⟨p, hp_len⟩
  have hlen : p.length ≤ 2 := by
    have : (p.length : ℕ∞) ≤ 2 := hp_len ▸ hed
    exact Nat.cast_le.mp this
  match p with
  | SimpleGraph.Walk.nil =>
    obtain ⟨a, b, rfl⟩ := sym2_exists_pair e₁
    exact ⟨a, a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b, Or.inl rfl⟩
  | SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil =>
    rcases hadj with ⟨_, x, hx1, hx2⟩
    exact ⟨x, x, hx1, hx2, Or.inl rfl⟩
  | @SimpleGraph.Walk.cons _ _ _ eMid _ h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) =>
    rcases h1 with ⟨_, x, hx1, hxMid⟩
    rcases h2 with ⟨_, y, hyMid, hy2⟩
    by_cases hxy : x = y
    · exact ⟨x, x, hx1, hxy ▸ hy2, Or.inl rfl⟩
    · have hadj_xy : G.Adj x y := by
        have hmem_e : (eMid : Sym2 V) ∈ G.edgeSet := eMid.2
        have heq : (eMid : Sym2 V) = s(x, y) :=
          (Sym2.mem_and_mem_iff hxy).mp ⟨hxMid, hyMid⟩
        rw [heq] at hmem_e
        exact G.mem_edgeSet.mp hmem_e
      exact ⟨x, y, hx1, hy2, Or.inr hadj_xy⟩
  | SimpleGraph.Walk.cons _ (SimpleGraph.Walk.cons _ (SimpleGraph.Walk.cons _ _)) =>
    simp [SimpleGraph.Walk.length] at hlen

/-- `StrongAdj G e₁.1 e₂.1` implies `G.lineGraph.edist e₁ e₂ ≤ 2`. -/
lemma strongAdj_to_lineGraph_edist_le_two
    {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet)
    (hstr : StrongAdj G e₁.1 e₂.1) :
    G.lineGraph.edist e₁ e₂ ≤ 2 := by
  rcases hstr with ⟨a, b, ha, hb, rfl | hab⟩
  · by_cases heq : e₁ = e₂
    · subst heq; simp
    · have hadj : G.lineGraph.Adj e₁ e₂ :=
        lineGraph_adj_iff_exists.mpr ⟨heq, a, ha, hb⟩
      exact (hadj.toWalk.edist_le).trans (by simp)
  · let e₃ : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
    have ha3 : a ∈ e₃.1 := Sym2.mem_mk_left a b
    have hb3 : b ∈ e₃.1 := Sym2.mem_mk_right a b
    by_cases h13 : e₁ = e₃
    · have hb1 : b ∈ e₁.1 := h13 ▸ hb3
      by_cases h12 : e₁ = e₂
      · subst h12; simp
      · have hadj : G.lineGraph.Adj e₁ e₂ :=
          lineGraph_adj_iff_exists.mpr ⟨h12, b, hb1, hb⟩
        exact (hadj.toWalk.edist_le).trans (by simp)
    · by_cases h32 : e₃ = e₂
      · have ha2 : a ∈ e₂.1 := h32 ▸ ha3
        by_cases h12 : e₁ = e₂
        · subst h12; simp
        · have hadj : G.lineGraph.Adj e₁ e₂ :=
            lineGraph_adj_iff_exists.mpr ⟨h12, a, ha, ha2⟩
          exact (hadj.toWalk.edist_le).trans (by simp)
      · have hadj13 : G.lineGraph.Adj e₁ e₃ :=
          lineGraph_adj_iff_exists.mpr ⟨h13, a, ha, ha3⟩
        have hadj32 : G.lineGraph.Adj e₃ e₂ :=
          lineGraph_adj_iff_exists.mpr ⟨h32, b, hb3, hb⟩
        let hw : G.lineGraph.Walk e₁ e₂ :=
          Walk.cons hadj13 (Walk.cons hadj32 Walk.nil)
        exact hw.edist_le.trans (by simp [hw])

/-- Exact equivalence between `C6Free G` and absence of closed Mathlib `Walk.IsCycle` of length 6. -/
theorem c6Free_iff_no_isCycle6 {V : Type*} (G : SimpleGraph V) :
    C6Free G ↔ ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  constructor
  · rintro hC6 ⟨u, p, hp, hlen⟩
    apply hC6
    refine ⟨fun i => p.getVert i.1, ?_, ?_⟩
    · intro a b hab
      have ha : a.1 ≤ p.length - 1 := by omega
      have hb : b.1 ≤ p.length - 1 := by omega
      exact Fin.ext (hp.getVert_injOn' ha hb hab)
    · intro i
      have hi : i.1 < p.length := by omega
      by_cases hwrap : i.1 + 1 < p.length
      · have hmod : (i.1 + 1) % 6 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [hmod]
        exact p.adj_getVert_succ hi
      · have hlast : i.1 + 1 = p.length := by omega
        have hmod : (i.1 + 1) % 6 = 0 := by rw [show i.1 + 1 = 6 by omega]
        have h1 := p.adj_getVert_succ hi
        rw [hlast, p.getVert_length] at h1
        dsimp only
        rwa [hmod, p.getVert_zero]
  · intro hC6 ⟨f, hf_inj, hf_adj⟩
    have h01 : G.Adj (f 0) (f 1) := hf_adj 0
    have h12 : G.Adj (f 1) (f 2) := hf_adj 1
    have h23 : G.Adj (f 2) (f 3) := hf_adj 2
    have h34 : G.Adj (f 3) (f 4) := hf_adj 3
    have h45 : G.Adj (f 4) (f 5) := hf_adj 4
    have h50 : G.Adj (f 5) (f 0) := hf_adj 5
    let p : G.Walk (f 0) (f 0) :=
      Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))
    apply hC6
    refine ⟨f 0, p, ?_, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [p, hf_inj.eq_iff]
    · simp [p]
    · simp [p, hf_inj.eq_iff]

/-- Headline Mathlib-stated upper bound (`k = 3, Δ = 6`): assuming UNSAT of all 392 CNFs in
    `leavesD6List`, every finite `C₆`-free graph `G` with `G.maxDegree ≤ 6` satisfies
    `C.card ≤ 20` for any distance-≤ 2 clique `C` in `G.lineGraph`. -/
theorem c6free_strong_clique_bound_deg6_mathlib
    (hUNSAT : ∀ leaf ∈ leavesD6List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD6 leaf) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 6)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 20 := by
  by_contra hgt
  have h21 : 21 ≤ C.card := by omega
  have hΔ' : MaxDegreeLe G 6 := fun v => by
    have hdeg : @SimpleGraph.degree (Fin N) G v
        (@Subtype.fintype (Fin N) _ (fun a => @SimpleGraph.neighborSet.memDecidable (Fin N) G v
          (fun a b => Classical.propDecidable (G.Adj a b)) a) (Fin.fintype N)) =
        G.degree v :=
      congrArg (@SimpleGraph.degree (Fin N) G v) (Subsingleton.elim _ _)
    exact hdeg ▸ (G.degree_le_maxDegree v).trans hΔ
  have hC' : IsStrongClique G C 21 := ⟨h21, hC_edges, fun e₁ h₁ e₂ h₂ =>
    strongAdj_of_lineGraph_edist_le_two G (hC_edges e₁ h₁) (hC_edges e₂ h₂)
      (hC_strong e₁ h₁ e₂ h₂ (hC_edges e₁ h₁) (hC_edges e₂ h₂))⟩
  have hC6' : C6Free G := (c6Free_iff_no_isCycle6 G).mpr hC6
  exact c6free_strong_clique_deg6_conditional hUNSAT G hΔ' C hC' hC6'

/-- Unconditional sharpness witness (`k = 3, Δ = 6`): the 15-vertex hairy `K₅` graph `H_{3,6}`
    has `G.maxDegree ≤ 6`, no closed `Walk.IsCycle` of length 6, and a line-graph `d ≤ 2`
    strong clique of size `20`. -/
theorem hairyK5_d6_sharpness :
    ∃ (G : SimpleGraph (Fin 15)) (_ : DecidableRel G.Adj) (C : Finset (Sym2 (Fin 15))),
      G.maxDegree ≤ 6 ∧
      (¬ ∃ (u : Fin 15) (p : G.Walk u u), p.IsCycle ∧ p.length = 6) ∧
      C.card = 20 ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ (e₁ : Sym2 (Fin 15)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin 15)) (_h₂ : e₂ ∈ C)
        (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
        G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) := by
  refine ⟨hairyK5Graph6, inferInstance, hairyK5Graph6.edgeFinset, ?_, ?_,
    hairyK5Graph6_edges_card, fun e he => (hairyK5Graph6.mem_edgeFinset).mp he, ?_⟩
  · exact hairyK5Graph6.maxDegree_le_of_forall_degree_le 6 hairyK5Graph6_maxDegreeLe
  · exact (c6Free_iff_no_isCycle6 hairyK5Graph6).mp hairyK5Graph6_c6Free
  · intro e₁ h₁ e₂ h₂ he₁ he₂
    exact strongAdj_to_lineGraph_edist_le_two hairyK5Graph6 ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
      (hairyK5Graph6_strongClique.pairwise_strong e₁ h₁ e₂ h₂)

#print axioms leavesD6List_length
#print axioms leavesD6List_nodup
#print axioms leavesD6Id_nodup
#print axioms cnfD6List_valid
#print axioms leavesD6List_covered
#print axioms c6free_6_21_implies_cases_sat
#print axioms c6free_strong_clique_deg6_conditional
#print axioms c6free_strong_clique_bound_deg6_mathlib
#print axioms hairyK5_d6_sharpness

end

end D6
