module

public import KGen.CCKP43M.Main
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-
  `KGen/Defs.lean`: Core definitions and Step 1 (`μ(H) ≤ 2 * k - 1` via verified CCKP43M):
  - `IsC2kFree`, subgraph and embedding monotonicity
  - `edgeInducedGraph` (ambient spanning subgraph `H = (V, S)` on `V`)
  - `matchingNumber`, `exists_max_matching`, `card_MVerts_eq_two_mul`
  - `exists_isPerfectMatching_iff_two_mul_matchingNumber`
  - `matchingNumber_le_two_k_sub_one` (Step 1 via `KGen.CCKP43M.cckp_lemma43_card_le` for `3 ≤ k`)
-/

namespace KGen

open scoped Classical
open SimpleGraph KGen.CCKP43M

@[expose] public section

/-- `C_{2k}`-freeness in pure Mathlib `Walk.IsCycle` terms. -/
def IsC2kFree {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k

lemma isC2kFree_of_le {V : Type*} {H G : SimpleGraph V} {k : ℕ} (hle : H ≤ G)
    (hG : IsC2kFree G k) : IsC2kFree H k := by
  rintro ⟨u, p, hp, hlen⟩
  exact hG ⟨u, p.mapLe hle, hp.mapLe hle, by simpa using hlen⟩

lemma isC2kFree_of_embedding {V W : Type*} {F : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (f : F ↪g G) (hG : IsC2kFree G k) : IsC2kFree F k := by
  rintro ⟨u, p, hp, hlen⟩
  exact hG ⟨f u, p.map f.toHom, hp.map f.injective, by simpa using hlen⟩

/-- Ambient spanning subgraph `H = (V, S)` of a strong clique `S ⊆ E(G)`. -/
def edgeInducedGraph {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, e ∈ G.edgeSet) : SimpleGraph V where
  Adj u v := s(u, v) ∈ S
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h => G.loopless.irrefl u (G.mem_edgeSet.mp (hS _ h))⟩

lemma edgeInducedGraph_le {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, e ∈ G.edgeSet) : edgeInducedGraph G S hS ≤ G := by
  intro u v huv
  exact G.mem_edgeSet.mp (hS _ huv)

lemma edgeInducedGraph_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, e ∈ G.edgeSet) :
    (edgeInducedGraph G S hS).edgeFinset = S := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet]
    rfl

lemma edgeInducedGraph_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, e ∈ G.edgeSet) (v : V) :
    (edgeInducedGraph G S hS).degree v ≤ G.degree v :=
  SimpleGraph.degree_le_of_le (edgeInducedGraph_le G S hS)

/-- Matching number `μ(H)` of a finite simple graph `H`. -/
noncomputable def matchingNumber {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  (H.edgeFinset.powerset.filter (IsMatchingSet H)).sup Finset.card

lemma card_le_matchingNumber {V : Type*} [Fintype V] {H : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) :
    M.card ≤ matchingNumber H := by
  refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨?_, hM⟩)
  rw [Finset.mem_powerset]
  intro e he
  exact SimpleGraph.mem_edgeFinset.mpr (hM.1 e he)

lemma exists_max_matching {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsMatchingSet H M ∧ M.card = matchingNumber H := by
  let S := H.edgeFinset.powerset.filter (IsMatchingSet H)
  have h0 : ∅ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨M, hMS, hMeq⟩ := Finset.exists_mem_eq_sup S ⟨∅, h0⟩ Finset.card
  exact ⟨M, (Finset.mem_filter.mp hMS).2, hMeq.symm⟩

lemma card_MVerts_eq_two_mul {V : Type*} {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : (MVerts M).card = 2 * M.card := by
  unfold MVerts
  rw [Finset.card_biUnion]
  · calc
      ∑ e ∈ M, e.toFinset.card = ∑ _e ∈ M, 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : H.Adj u v := H.mem_edgeSet.mp (hM.1 _ he)
          exact Sym2.card_toFinset_of_not_isDiag s(u, v) (by simp [H.ne_of_adj huv])
      _ = M.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * M.card := Nat.mul_comm _ _
  · intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    exact hne (hM.2 e₁ he₁ e₂ he₂ v hv₁ hv₂)

lemma two_mul_matchingNumber_le_card {V : Type*} [Fintype V] (H : SimpleGraph V) :
    2 * matchingNumber H ≤ Fintype.card V := by
  obtain ⟨M, hM, hcard⟩ := exists_max_matching H
  rw [← hcard, ← card_MVerts_eq_two_mul hM]
  exact Finset.card_le_univ (MVerts M)

/-- Bridge between `IsPerfectMatching` and `matchingNumber`: `H` has a 1-factor iff `2 * μ(H) = |V|`. -/
lemma exists_isPerfectMatching_iff_two_mul_matchingNumber {V : Type*} [Fintype V]
    (H : SimpleGraph V) :
    (∃ M : H.Subgraph, M.IsPerfectMatching) ↔ 2 * matchingNumber H = Fintype.card V := by
  constructor
  · rintro ⟨M, hM_match, hM_span⟩
    let Mset : Finset (Sym2 V) := H.edgeFinset.filter (fun e => e ∈ M.edgeSet)
    have hMset : IsMatchingSet H Mset :=
      isMatchingSet_of_subgraph_isMatching hM_match (fun e he => (Finset.mem_filter.mp he).2)
    have hcover : MVerts Mset = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro v
      obtain ⟨w, hvw, _⟩ := hM_match (hM_span v)
      refine mem_MVerts_iff.mpr ⟨s(v, w), Finset.mem_filter.mpr ⟨?_, ?_⟩, Sym2.mem_mk_left v w⟩
      · exact SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr (M.adj_sub hvw))
      · exact Subgraph.mem_edgeSet.mpr hvw
    have hcard_eq : 2 * Mset.card = Fintype.card V := by
      rw [← card_MVerts_eq_two_mul hMset, hcover, Finset.card_univ]
    have hle := card_le_matchingNumber hMset
    have hle2 := two_mul_matchingNumber_le_card H
    omega
  · intro hμ
    obtain ⟨M, hM, hMcard⟩ := exists_max_matching H
    have hcard_verts : (MVerts M).card = Fintype.card V := by
      rw [card_MVerts_eq_two_mul hM, hMcard, hμ]
    have huniv : MVerts M = Finset.univ :=
      Finset.eq_univ_of_card (MVerts M) hcard_verts
    obtain ⟨S, hS_match, hS_edge⟩ := exists_subgraph_isMatching_of_isMatchingSet hM
    refine ⟨S, hS_match, fun v => ?_⟩
    have hv : v ∈ MVerts M := huniv ▸ Finset.mem_univ v
    obtain ⟨e, he, hve⟩ := mem_MVerts_iff.mp hv
    have heS : e ∈ S.edgeSet := hS_edge.symm ▸ he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
    rw [hw, Subgraph.mem_edgeSet] at heS
    exact S.edge_vert heS

/-- **Step 1 (`PROOF_A1.md` Lemma 2.1):** via verified `KGen.CCKP43M.cckp_lemma43_card_le` for all `k ≥ 3`. -/
theorem matchingNumber_le_two_k_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 3 ≤ k) (hC2k : IsC2kFree G k) (S : Finset (Sym2 V))
    (hS : IsStrongCliqueSet G S) :
    matchingNumber (edgeInducedGraph G S hS.1) ≤ 2 * k - 1 := by
  let H := edgeInducedGraph G S hS.1
  obtain ⟨M, hM, hMcard⟩ := exists_max_matching H
  have hMS : M ⊆ S := by
    intro e he
    have heH : e ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hM.1 e he)
    rwa [edgeInducedGraph_edgeFinset] at heH
  have hMG : IsMatchingSet G M :=
    ⟨fun e he => hS.1 e (hMS he), hM.2⟩
  have hle := cckp_lemma43_card_le G hk hC2k S M hS hMS hMG
  simpa [H, hMcard] using hle

#print axioms matchingNumber_le_two_k_sub_one

end

end KGen
