import MathProofs.DesignatedAntichainBalance.FourCapOne
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Omission-Graph Inheritance and Ramsey Transfer to Four-Label Balance

Formalizes `balance-omission-ramsey.md` unconditionally on arbitrary finite posets, combining
exact omission-graph inheritance with `FourCapOne.four_cap_one_balance`:
- `omissionGraph`: the graph on designated antichain `T` joining `x ≠ y` whenever some
  distinguishing outsider (`lowerDist T ∪ upperDist T`) omits both `x` and `y`,
- `hasSideCaps_one_of_indepSet`: exact inheritance — any independent subset `S ⊆ T` of
  `omissionGraph T` satisfies `HasSideCaps S 1 1` with no assumptions on neutral relations,
- `indep_four_omission_balance`: any independent 4-set in `omissionGraph T` yields
  `HasBalanceMargin T (1 / 3 + 10 / (3 * (|α| + 4)^2))`,
- `ramsey_R34_nine`: every triangle-free simple graph on `≥ 9` vertices has an independent 4-set,
- `triangle_free_nine_balance`: `9 ≤ T.card` and triangle-free `omissionGraph T` implies balance,
- `bipartite_seven_balance`: `7 ≤ T.card` and 2-colorable `omissionGraph T` implies balance,
- `two_matchings_bipartite`: union of two edge-disjoint (or general) matchings is 2-colorable,
  yielding `two_matchings_seven_balance`.
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

section OmissionGraph

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Two distinct labels in `T` are adjacent in the omission graph if some distinguishing outsider
(either in `lowerDist T` or `upperDist T`) is incomparable with both. -/
def omissionGraph (T : Finset α) : SimpleGraph T where
  Adj x y := x ≠ y ∧
    ∃ z : α, (z ∈ lowerDist T ∨ z ∈ upperDist T) ∧
      x.1 ∈ omissionSet T z ∧ y.1 ∈ omissionSet T z
  symm := ⟨fun _ _ ⟨hne, z, hz, hx, hy⟩ => ⟨hne.symm, z, hz, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Exact inheritance (`balance-omission-ramsey.md`): any subset `S ⊆ T` whose induced elements are
pairwise nonadjacent in `omissionGraph T` satisfies `HasSideCaps S 1 1`. -/
theorem hasSideCaps_one_of_indepSet {T S : Finset α} (hT : IsDesignatedAntichain T) (hST : S ⊆ T)
    (hind : ∀ x : S, ∀ y : S, x ≠ y →
      ¬ (omissionGraph T).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩) :
    HasSideCaps S 1 1 := by
  classical
  have hle1 : ∀ z : α, (z ∈ lowerDist T ∨ z ∈ upperDist T) → (omissionSet S z).card ≤ 1 := by
    intro z hz
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hne
    have haS : a ∈ S := (mem_omissionSet.1 ha).1
    have hbS : b ∈ S := (mem_omissionSet.1 hb).1
    have hneS : (⟨a, haS⟩ : S) ≠ ⟨b, hbS⟩ := fun h => hne (congrArg Subtype.val h)
    have hneT : (⟨a, hST haS⟩ : T) ≠ ⟨b, hST hbS⟩ := fun h => hne (congrArg Subtype.val h)
    exact hind ⟨a, haS⟩ ⟨b, hbS⟩ hneS
      ⟨hneT, z, hz, mem_omissionSet.2 ⟨hST haS, (mem_omissionSet.1 ha).2⟩,
        mem_omissionSet.2 ⟨hST hbS, (mem_omissionSet.1 hb).2⟩⟩
  exact ⟨fun d hd => hle1 d (Or.inl (lowerDist_subset_of_subset hT hST hd)),
         fun u hu => hle1 u (Or.inr (upperDist_subset_of_subset hT hST hu))⟩

/-- **Independent 4-Set Transfer Theorem**: any independent 4-subset `S ⊆ T` of `omissionGraph T`
yields full-poset balance margin `1 / 3 + 10 / (3 * (|α| + 4)^2)` in `T`. -/
theorem indep_four_omission_balance {T S : Finset α} (hT : IsDesignatedAntichain T) (hST : S ⊆ T)
    (hcard : 4 ≤ S.card)
    (hind : ∀ x : S, ∀ y : S, x ≠ y →
      ¬ (omissionGraph T).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩) :
    HasBalanceMargin T (1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2)) :=
  (four_cap_one_balance (hT.subset hST) hcard (hasSideCaps_one_of_indepSet hT hST hind)).mono hST

end OmissionGraph

section GraphRamsey

/-- Ramsey `R(3, 3) = 6`: every triangle-free simple graph on a finset `U` of size `≥ 6` contains a
3-element independent subset. -/
theorem ramsey_R33_six {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) {U : Finset V} (hU : 6 ≤ U.card) :
    ∃ I ⊆ U, I.card = 3 ∧ (I : Set V).Pairwise fun x y => ¬ G.Adj x y := by
  have hne : U.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, haU⟩ := hne
  let N := (U.erase a).filter fun x => G.Adj a x
  let M := (U.erase a).filter fun x => ¬ G.Adj a x
  have hpart : N.card + M.card = (U.erase a).card := by
    have hu : N ∪ M = U.erase a := by
      ext x; simp only [N, M, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint N M := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hUer : (U.erase a).card = U.card - 1 := Finset.card_erase_of_mem haU
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨I, hIN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hIcard, ?_⟩
    intro x hx y hy hne_xy hadj
    have hxN := Finset.mem_filter.1 (hIN hx)
    have hyN := Finset.mem_filter.1 (hIN hy)
    have hxa : a ≠ x := (Finset.mem_erase.1 hxN.1).1.symm
    have hya : a ≠ y := (Finset.mem_erase.1 hyN.1).1.symm
    have hcl : G.IsNClique 3 {a, x, y} := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact False.elim (huv rfl)
        · exact hxN.2
        · exact hyN.2
        · exact (G.adj_comm _ _).1 hxN.2
        · exact False.elim (huv rfl)
        · exact hadj
        · exact (G.adj_comm _ _).1 hyN.2
        · exact (G.adj_comm _ _).1 hadj
        · exact False.elim (huv rfl)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hne_xy]
        simp [hxa, hya]
    exact htf {a, x, y} hcl
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨T3, hT3M, hT3card⟩ := Finset.exists_subset_card_eq hM3
    -- `T3` cannot be a triangle, so it contains two distinct nonadjacent vertices `x, y`!
    have hnotcl : ¬ G.IsNClique 3 T3 := htf T3
    have hpair : ∃ x ∈ T3, ∃ y ∈ T3, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hall; push Not at hall
      exact hnotcl ⟨fun x hx y hy hne => hall x hx y hy hne, hT3card⟩
    obtain ⟨x, hxT, y, hyT, hxy, hnotadj⟩ := hpair
    have hxM := Finset.mem_filter.1 (hT3M hxT)
    have hyM := Finset.mem_filter.1 (hT3M hyT)
    have hax : a ≠ x := (Finset.mem_erase.1 hxM.1).1.symm
    have hay : a ≠ y := (Finset.mem_erase.1 hyM.1).1.symm
    refine ⟨{a, x, y}, ?_, ?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact haU
      · exact (Finset.mem_erase.1 hxM.1).2
      · exact (Finset.mem_erase.1 hyM.1).2
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [hax, hay]
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact False.elim (huv rfl)
      · exact hxM.2
      · exact hyM.2
      · exact fun h => hxM.2 ((G.adj_comm _ _).1 h)
      · exact False.elim (huv rfl)
      · exact hnotadj
      · exact fun h => hyM.2 ((G.adj_comm _ _).1 h)
      · exact fun h => hnotadj ((G.adj_comm _ _).1 h)
      · exact False.elim (huv rfl)

/-- **Ramsey `R(3, 4) = 9`**: every triangle-free simple graph on `≥ 9` vertices contains a
4-element independent set. -/
theorem ramsey_R34_nine {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (hcard : 9 ≤ Fintype.card V) :
    ∃ I : Finset V, I.card = 4 ∧ (I : Set V).Pairwise fun x y => ¬ G.Adj x y := by
  obtain ⟨W, _, hWcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hcard)
  let GW : SimpleGraph W := G.induce (W : Set V)
  have htfW : GW.CliqueFree 3 := by
    intro s hs
    have hcl : G.IsNClique 3 (s.map (Function.Embedding.subtype _)) := by
      refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
      exact hs.1 hx' hy' (fun h => hne (congrArg Subtype.val h))
    exact htf _ hcl
  by_cases hdeg4 : ∃ v : W, 4 ≤ GW.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    obtain ⟨I', hI'N, hI'card⟩ := Finset.exists_subset_card_eq hv
    refine ⟨I'.map (Function.Embedding.subtype _), by rw [Finset.card_map]; exact hI'card, ?_⟩
    intro x hx y hy hne hadj
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    have hxv : GW.Adj v x' := (SimpleGraph.mem_neighborFinset GW v x').1 (hI'N hx')
    have hyv : GW.Adj v y' := (SimpleGraph.mem_neighborFinset GW v y').1 (hI'N hy')
    have hne' : x' ≠ y' := fun h => hne (congrArg Subtype.val h)
    have hvx : v ≠ x' := hxv.ne
    have hvy : v ≠ y' := hyv.ne
    exact htfW {v, x', y'} ⟨by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact False.elim (hab rfl)
      · exact hxv
      · exact hyv
      · exact (GW.adj_comm _ _).1 hxv
      · exact False.elim (hab rfl)
      · exact hadj
      · exact (GW.adj_comm _ _).1 hyv
      · exact (GW.adj_comm _ _).1 hadj
      · exact False.elim (hab rfl), by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne']; simp [hvx, hvy]⟩
  · push Not at hdeg4
    by_cases hdeg2 : ∃ v : W, GW.degree v ≤ 2
    · obtain ⟨v, hv⟩ := hdeg2
      let U : Finset W := (Finset.univ.erase v) \ GW.neighborFinset v
      have hsubN : GW.neighborFinset v ⊆ Finset.univ.erase v := by
        intro u hu
        exact Finset.mem_erase.2 ⟨((SimpleGraph.mem_neighborFinset GW v u).1 hu).ne.symm,
          Finset.mem_univ _⟩
      have hUcard : 6 ≤ U.card := by
        have hW9 : Fintype.card W = 9 := by rw [Fintype.card_coe]; exact hWcard
        have h1 : U.card = (Finset.univ.erase v).card - (GW.neighborFinset v).card :=
          Finset.card_sdiff_of_subset hsubN
        have h2 : (Finset.univ.erase v).card = 8 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hW9]
        have h3 : (GW.neighborFinset v).card ≤ 2 := hv
        omega
      obtain ⟨I3, hI3U, hI3card, hI3ind⟩ := ramsey_R33_six GW htfW hUcard
      have hv_not : v ∉ I3 := fun hvI =>
        (Finset.mem_erase.1 (Finset.mem_sdiff.1 (hI3U hvI)).1).1 rfl
      refine ⟨(insert v I3).map (Function.Embedding.subtype _), ?_, ?_⟩
      · rw [Finset.card_map, Finset.card_insert_of_notMem hv_not, hI3card]
      · intro x hx y hy hne hadj
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
        have hne' : x' ≠ y' := fun h => hne (congrArg Subtype.val h)
        rcases Finset.mem_insert.1 hx' with rfl | hxI <;>
          rcases Finset.mem_insert.1 hy' with rfl | hyI
        · exact hne' rfl
        · exact (Finset.mem_sdiff.1 (hI3U hyI)).2
            ((SimpleGraph.mem_neighborFinset GW x' y').2 hadj)
        · exact (Finset.mem_sdiff.1 (hI3U hxI)).2
            ((SimpleGraph.mem_neighborFinset GW y' x').2 ((G.adj_comm _ _).1 hadj))
        · exact hI3ind hxI hyI hne' hadj
    · push Not at hdeg2
      have hall3 : ∀ v : W, GW.degree v = 3 := fun v => by
        have h1 := hdeg4 v; have h2 := hdeg2 v; omega
      have hsum := GW.sum_degrees_eq_twice_card_edges
      have h27 : 27 = 2 * GW.edgeFinset.card := by
        have h1 : ∑ v : W, GW.degree v = 27 := by
          simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hWcard,
            smul_eq_mul]
        omega
      omega

end GraphRamsey

section OmissionRamseyCorollaries

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- **Triangle-Free Omission Graph Balance Theorem (`|T| ≥ 9`)**:
in any finite poset `α`, if `9 ≤ T.card` and `omissionGraph T` is triangle-free, then `T` has a
pair with orientation probabilities both at least `1 / 3 + 10 / (3 * (|α| + 4)^2)`. -/
theorem triangle_free_nine_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcard : 9 ≤ T.card) (htf : (omissionGraph T).CliqueFree 3) :
    HasBalanceMargin T (1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2)) := by
  classical
  have hcard' : 9 ≤ Fintype.card T := by rwa [Fintype.card_coe]
  obtain ⟨I, hIcard, hIind⟩ := ramsey_R34_nine (omissionGraph T) htf hcard'
  let S : Finset α := I.map (Function.Embedding.subtype _)
  have hST : S ⊆ T := fun x hx => by obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx; exact y.2
  have hScard : 4 ≤ S.card := by rw [Finset.card_map]; omega
  refine indep_four_omission_balance hT hST hScard fun x y hne => ?_
  have hxI : ⟨x.1, hST x.2⟩ ∈ I := by
    obtain ⟨u, hu, huEq⟩ := Finset.mem_map.1 x.2
    have : u = ⟨x.1, hST x.2⟩ := Subtype.ext huEq
    exact this ▸ hu
  have hyI : ⟨y.1, hST y.2⟩ ∈ I := by
    obtain ⟨u, hu, huEq⟩ := Finset.mem_map.1 y.2
    have : u = ⟨y.1, hST y.2⟩ := Subtype.ext huEq
    exact this ▸ hu
  exact hIind hxI hyI (fun h => hne (Subtype.ext (congrArg (Subtype.val : T → α) h)))

/-- **Bipartite Omission Graph Balance Theorem (`|T| ≥ 7`)**:
if `7 ≤ T.card` and `omissionGraph T` is 2-colorable (in particular, if the size-2 omission types
on each side form matchings), then `T` has a pair with orientation probabilities both at least
`1 / 3 + 10 / (3 * (|α| + 4)^2)`. -/
theorem bipartite_seven_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcard : 7 ≤ T.card) (hbip : Nonempty ((omissionGraph T).Coloring (Fin 2))) :
    HasBalanceMargin T (1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2)) := by
  classical
  obtain ⟨col⟩ := hbip
  let I0 : Finset T := Finset.univ.filter fun v => col v = 0
  let I1 : Finset T := Finset.univ.filter fun v => col v = 1
  have hpart : I0.card + I1.card = T.card := by
    have hu : I0 ∪ I1 = Finset.univ := by
      ext v; simp only [I0, I1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt := (col v).isLt
      rcases (show (col v).val = 0 ∨ (col v).val = 1 by omega) with h0 | h1
      · exact ⟨fun _ => trivial, fun _ =>
          Or.inl (Fin.ext (show (col v).val = (0 : Fin 2).val from h0))⟩
      · exact ⟨fun _ => trivial, fun _ =>
          Or.inr (Fin.ext (show (col v).val = (1 : Fin 2).val from h1))⟩
    have hd : Disjoint I0 I1 := Finset.disjoint_filter.2 fun v _ h0 h1 => by
      rw [h0] at h1; exact (by decide : (0 : Fin 2) ≠ 1) h1
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_coe]
  have hge4 : ∃ c : Fin 2, 4 ≤ (Finset.univ.filter fun v : T => col v = c).card := by
    by_cases h0 : 4 ≤ I0.card
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      change 4 ≤ I1.card; omega
  obtain ⟨c, hc⟩ := hge4
  let I : Finset T := Finset.univ.filter fun v => col v = c
  let S : Finset α := I.map (Function.Embedding.subtype _)
  have hST : S ⊆ T := fun x hx => by obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx; exact y.2
  have hScard : 4 ≤ S.card := by rw [Finset.card_map]; exact hc
  refine indep_four_omission_balance hT hST hScard fun x y _ hadj => ?_
  have hxI : col ⟨x.1, hST x.2⟩ = c := by
    obtain ⟨u, hu, huEq⟩ := Finset.mem_map.1 x.2
    have hEq : u = ⟨x.1, hST x.2⟩ := Subtype.ext huEq
    exact hEq ▸ (Finset.mem_filter.1 hu).2
  have hyI : col ⟨y.1, hST y.2⟩ = c := by
    obtain ⟨u, hu, huEq⟩ := Finset.mem_map.1 y.2
    have hEq : u = ⟨y.1, hST y.2⟩ := Subtype.ext huEq
    exact hEq ▸ (Finset.mem_filter.1 hu).2
  exact col.valid hadj (hxI.trans hyI.symm)

/-- A simple graph whose edges are covered by two matchings (graphs of maximum degree `≤ 1`) is
2-colorable. -/
theorem two_matchings_bipartite.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G M1 M2 : SimpleGraph V)
    (hcov : ∀ u v, G.Adj u v → M1.Adj u v ∨ M2.Adj u v)
    (hM1 : ∀ u v w, M1.Adj u v → M1.Adj u w → v = w)
    (hM2 : ∀ u v w, M2.Adj u v → M2.Adj u w → v = w) :
    Nonempty (G.Coloring (Fin 2)) := by
  classical
  -- Strong induction on `Fintype.card V` via `Nat.strongRecOn`.
  suffices h : ∀ n : Nat, ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (M1 M2 : SimpleGraph W),
        (∀ u v w, M1.Adj u v → M1.Adj u w → v = w) →
        (∀ u v w, M2.Adj u v → M2.Adj u w → v = w) →
        ∃ c : W → Fin 2, ∀ u v, (M1.Adj u v ∨ M2.Adj u v) → c u ≠ c v by
    obtain ⟨c, hc⟩ := h (Fintype.card V) V rfl M1 M2 hM1 hM2
    exact ⟨SimpleGraph.Coloring.mk c fun hadj => hc _ _ (hcov _ _ hadj)⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ hcard M1 M2 hM1 hM2
    by_cases hempty : IsEmpty W
    · exact ⟨fun x => hempty.elim x, fun u => hempty.elim u⟩
    rw [not_isEmpty_iff] at hempty
    -- Case 1: some vertex has ≤ 1 neighbor in `M1 ∪ M2`.
    by_cases hdeg1 : ∃ v : W, ∃ w : W, ∀ u : W, (M1.Adj v u ∨ M2.Adj v u) → u = w
    · obtain ⟨v, w, hvw⟩ := hdeg1
      let W' := { x : W // x ≠ v }
      have hcard' : Fintype.card W' < n := by
        rw [← hcard, Fintype.card_subtype_compl, show Fintype.card { x : W // x = v } = 1 by simp]
        have hpos : 0 < Fintype.card W := Fintype.card_pos
        omega
      let M1' : SimpleGraph W' := M1.induce { x : W | x ≠ v }
      let M2' : SimpleGraph W' := M2.induce { x : W | x ≠ v }
      have hM1' : ∀ u x y, M1'.Adj u x → M1'.Adj u y → x = y :=
        fun u x y hx hy => Subtype.ext (hM1 u.1 x.1 y.1 hx hy)
      have hM2' : ∀ u x y, M2'.Adj u x → M2'.Adj u y → x = y :=
        fun u x y hx hy => Subtype.ext (hM2 u.1 x.1 y.1 hx hy)
      obtain ⟨c', hc'⟩ := ih (Fintype.card W') hcard' W' rfl M1' M2' hM1' hM2'
      let cv : Fin 2 := if hw : w = v then 0 else if c' ⟨w, hw⟩ = 0 then 1 else 0
      refine ⟨fun x => if hx : x = v then cv else c' ⟨x, hx⟩, ?_⟩
      intro u x hux
      by_cases hu : u = v
      · subst hu
        have hxw : x = w := hvw x hux
        have hxv : x ≠ u := fun h => by
          subst h; rcases hux with h1 | h2
          · exact M1.loopless.irrefl _ h1
          · exact M2.loopless.irrefl _ h2
        have hwv : w ≠ u := hxw ▸ hxv
        simp only [↓reduceDIte, cv, hwv, hxw]
        by_cases hc0 : c' ⟨w, hwv⟩ = 0
        · simp [hc0]
        · have h1 : c' ⟨w, hwv⟩ = 1 := by
            have hlt := (c' ⟨w, hwv⟩).isLt
            exact Fin.ext (by
              have h0 : (c' ⟨w, hwv⟩).val ≠ 0 := fun hz => hc0 (Fin.ext hz)
              omega)
          simp [h1]
      · by_cases hx : x = v
        · subst hx
          have hux' : M1.Adj x u ∨ M2.Adj x u :=
            hux.imp (fun h => (M1.adj_comm _ _).1 h) (fun h => (M2.adj_comm _ _).1 h)
          have huw : u = w := hvw u hux'
          have hwv : w ≠ x := huw ▸ hu
          simp only [↓reduceDIte, cv, hwv, huw]
          by_cases hc0 : c' ⟨w, hwv⟩ = 0
          · simp [hc0]
          · have h1 : c' ⟨w, hwv⟩ = 1 := by
              have hlt := (c' ⟨w, hwv⟩).isLt
              exact Fin.ext (by
                have h0 : (c' ⟨w, hwv⟩).val ≠ 0 := fun hz => hc0 (Fin.ext hz)
                omega)
            simp [h1]
        · simp only [hu, hx, ↓reduceDIte]
          exact hc' ⟨u, hu⟩ ⟨x, hx⟩ hux
    · -- Case 2: every vertex has a unique M1-neighbor `f1 x ≠ x` and M2-neighbor `f2 x ≠ x`,
      -- with `f1 x ≠ f2 x`. Peel off the alternating even cycle of an arbitrary `v₀`.
      have h1ex : ∀ v : W, ∃ w : W, M1.Adj v w := by
        intro v; by_contra hno; push Not at hno
        by_cases h2ex : ∃ w, M2.Adj v w
        · obtain ⟨w, hw⟩ := h2ex
          exact hdeg1 ⟨v, w, fun u hu => by
            rcases hu with h1 | h2
            · exact False.elim (hno u h1)
            · exact hM2 v u w h2 hw⟩
        · push Not at h2ex
          exact hdeg1 ⟨v, v, fun u hu => by
            rcases hu with h1 | h2
            · exact False.elim (hno u h1)
            · exact False.elim (h2ex u h2)⟩
      have h2ex : ∀ v : W, ∃ w : W, M2.Adj v w := by
        intro v; by_contra hno; push Not at hno
        obtain ⟨w, hw⟩ := h1ex v
        exact hdeg1 ⟨v, w, fun u hu => by
          rcases hu with h1 | h2
          · exact hM1 v u w h1 hw
          · exact False.elim (hno u h2)⟩
      let f1 : W → W := fun v => Classical.choose (h1ex v)
      let f2 : W → W := fun v => Classical.choose (h2ex v)
      have hf1_adj : ∀ v, M1.Adj v (f1 v) := fun v => Classical.choose_spec (h1ex v)
      have hf2_adj : ∀ v, M2.Adj v (f2 v) := fun v => Classical.choose_spec (h2ex v)
      have hf1_eq : ∀ u v, M1.Adj u v → v = f1 u := fun u v h => hM1 u v (f1 u) h (hf1_adj u)
      have hf2_eq : ∀ u v, M2.Adj u v → v = f2 u := fun u v h => hM2 u v (f2 u) h (hf2_adj u)
      have hf1_inv : ∀ v, f1 (f1 v) = v := fun v =>
        (hf1_eq (f1 v) v ((M1.adj_comm _ _).1 (hf1_adj v))).symm
      have hf2_inv : ∀ v, f2 (f2 v) = v := fun v =>
        (hf2_eq (f2 v) v ((M2.adj_comm _ _).1 (hf2_adj v))).symm
      let ψ : W → W := fun v => f2 (f1 v)
      let ψi : W → W := fun v => f1 (f2 v)
      have hψi_ψ : ∀ v, ψi (ψ v) = v := fun v => by simp only [ψ, ψi, hf2_inv, hf1_inv]
      have hψ_ψi : ∀ v, ψ (ψi v) = v := fun v => by simp only [ψ, ψi, hf1_inv, hf2_inv]
      have hf1_ψ : ∀ k v, f1 (ψ^[k] v) = ψi^[k] (f1 v) := by
        intro k; induction k with
        | zero => intro v; rfl
        | succ k ihk =>
          intro v
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihk]
      have hψi_ψ_iter : ∀ k v, ψi^[k] (ψ^[k] v) = v := by
        intro k; induction k with
        | zero => intro v; rfl
        | succ k ihk =>
          intro v
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihk, hψi_ψ]
      have hψ_ψi_iter : ∀ k v, ψ^[k] (ψi^[k] v) = v := by
        intro k; induction k with
        | zero => intro v; rfl
        | succ k ihk =>
          intro v
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihk, hψ_ψi]
      obtain ⟨v₀⟩ := hempty
      let A : Finset W := Finset.univ.filter fun y => ∃ k : Nat, ψ^[k] v₀ = y
      let B : Finset W := Finset.univ.filter fun y => ∃ k : Nat, f1 (ψ^[k] v₀) = y
      have hAB_disj : Disjoint A B := by
        refine Finset.disjoint_filter.2 fun y _ ⟨k, hk⟩ ⟨j, hj⟩ => ?_
        have h1 : ψ^[k] v₀ = ψi^[j] (f1 v₀) := by rw [hk, ← hj, hf1_ψ]
        have h2 : ψ^[j + k] v₀ = f1 v₀ := by
          rw [Function.iterate_add_apply, h1, hψ_ψi_iter]
        rcases Nat.even_or_odd (j + k) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr, ← two_mul, mul_comm, Function.iterate_mul] at h2
          have h3 : ψ^[r] v₀ = f1 (ψ^[r] v₀) := by
            have := congrArg (ψi^[r]) h2
            rw [show (ψ^[r])^[2] v₀ = ψ^[r] (ψ^[r] v₀) from rfl, hψi_ψ_iter, ← hf1_ψ] at this
            exact this
          exact M1.loopless.irrefl (f1 (ψ^[r] v₀)) (h3 ▸ hf1_adj (ψ^[r] v₀))
        · have hr' : j + k = r + (1 + r) := by omega
          rw [hr', Function.iterate_add_apply, Function.iterate_add_apply] at h2
          have h3 : f2 (f1 (ψ^[r] v₀)) = f1 (ψ^[r] v₀) := by
            have := congrArg (ψi^[r]) h2
            rw [hψi_ψ_iter, ← hf1_ψ] at this
            exact this
          have hadj := hf2_adj (f1 (ψ^[r] v₀)); rw [h3] at hadj
          exact M2.loopless.irrefl _ hadj
      have hA_ψ : ∀ y ∈ A, ψ y ∈ A := by
        intro y hy
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hy).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k + 1, by rw [Function.iterate_succ_apply']⟩
      have hA_ψi : ∀ y ∈ A, ψi y ∈ A := by
        have himg : A.image ψ = A := Finset.eq_of_subset_of_card_le
          (fun z hz => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz; exact hA_ψ y hy)
          (by rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective hψi_ψ)])
        intro y hy
        rw [← himg] at hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rwa [hψi_ψ]
      have hA_f1 : ∀ y ∈ A, f1 y ∈ B := fun y hy => by
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hy).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k, rfl⟩
      have hA_f2 : ∀ y ∈ A, f2 y ∈ B := fun y hy => by
        have h := hA_f1 (ψi y) (hA_ψi y hy)
        simpa only [ψi, hf1_inv] using h
      have hB_f1 : ∀ y ∈ B, f1 y ∈ A := fun y hy => by
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hy).2
        rw [hf1_inv]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k, rfl⟩
      have hB_f2 : ∀ y ∈ B, f2 y ∈ A := fun y hy => by
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hy).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k + 1, by rw [Function.iterate_succ_apply']⟩
      let C : Finset W := A ∪ B
      have hv0C : v₀ ∈ C := Finset.mem_union_left B
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩)
      let W' := { x : W // x ∉ C }
      have hcard' : Fintype.card W' < n := by
        rw [← hcard, Fintype.card_subtype]
        have hlt : (Finset.univ.filter fun x => x ∉ C).card < (Finset.univ : Finset W).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq =>
            (Finset.mem_filter.1
              (show v₀ ∈ Finset.univ.filter (fun x => x ∉ C) from
                heq.symm ▸ Finset.mem_univ v₀)).2 hv0C⟩)
        simpa using hlt
      let M1' : SimpleGraph W' := M1.induce { x : W | x ∉ C }
      let M2' : SimpleGraph W' := M2.induce { x : W | x ∉ C }
      have hM1' : ∀ u x y, M1'.Adj u x → M1'.Adj u y → x = y :=
        fun u x y hx hy => Subtype.ext (hM1 u.1 x.1 y.1 hx hy)
      have hM2' : ∀ u x y, M2'.Adj u x → M2'.Adj u y → x = y :=
        fun u x y hx hy => Subtype.ext (hM2 u.1 x.1 y.1 hx hy)
      obtain ⟨c', hc'⟩ := ih (Fintype.card W') hcard' W' rfl M1' M2' hM1' hM2'
      refine ⟨fun x => if hA : x ∈ A then 0 else if hB : x ∈ B then 1
          else c' ⟨x, fun hx => (Finset.mem_union.1 hx).elim hA hB⟩, ?_⟩
      intro u x hux
      have hstep : ∀ y z, (M1.Adj y z ∨ M2.Adj y z) →
          (y ∈ A → z ∈ B) ∧ (y ∈ B → z ∈ A) := by
        intro y z hyz
        rcases hyz with h1 | h2
        · have hz := hf1_eq y z h1; subst hz; exact ⟨hA_f1 y, hB_f1 y⟩
        · have hz := hf2_eq y z h2; subst hz; exact ⟨hA_f2 y, hB_f2 y⟩
      have hux_sym : M1.Adj x u ∨ M2.Adj x u :=
        hux.imp (fun h => (M1.adj_comm _ _).1 h) (fun h => (M2.adj_comm _ _).1 h)
      by_cases huA : u ∈ A
      · have hxB : x ∈ B := (hstep u x hux).1 huA
        have hxA : x ∉ A := Finset.disjoint_right.1 hAB_disj hxB
        simp [huA, hxA, hxB]
      · by_cases huB : u ∈ B
        · have hxA : x ∈ A := (hstep u x hux).2 huB
          simp [huA, huB, hxA]
        · have hxA : x ∉ A := fun h => huB ((hstep x u hux_sym).1 h)
          have hxB : x ∉ B := fun h => huA ((hstep x u hux_sym).2 h)
          simp only [huA, huB, hxA, hxB, ↓reduceDIte]
          exact hc' ⟨u, fun h => (Finset.mem_union.1 h).elim huA huB⟩
            ⟨x, fun h => (Finset.mem_union.1 h).elim hxA hxB⟩ hux

/-- **Two-Matchings Balance Theorem (`|T| ≥ 7`)**:
if `7 ≤ T.card` and the lower and upper size-2 omission types each form a matching on `T` (every
label lies in at most one lower pair omission and at most one upper pair omission), then `T` has a
pair with orientation probabilities both at least `1 / 3 + 10 / (3 * (|α| + 4)^2)`. -/
theorem two_matchings_seven_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcard : 7 ≤ T.card)
    (hL : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z →
      (∃ d ∈ lowerDist T, x ∈ omissionSet T d ∧ y ∈ omissionSet T d) →
      (∃ d ∈ lowerDist T, x ∈ omissionSet T d ∧ z ∈ omissionSet T d) → y = z)
    (hU : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z →
      (∃ u ∈ upperDist T, x ∈ omissionSet T u ∧ y ∈ omissionSet T u) →
      (∃ u ∈ upperDist T, x ∈ omissionSet T u ∧ z ∈ omissionSet T u) → y = z) :
    HasBalanceMargin T (1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2)) := by
  let M1 : SimpleGraph T :=
    { Adj := fun x y => x ≠ y ∧ ∃ d ∈ lowerDist T, x.1 ∈ omissionSet T d ∧ y.1 ∈ omissionSet T d
      symm := ⟨fun _ _ ⟨hne, d, hd, hx, hy⟩ => ⟨hne.symm, d, hd, hy, hx⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let M2 : SimpleGraph T :=
    { Adj := fun x y => x ≠ y ∧ ∃ u ∈ upperDist T, x.1 ∈ omissionSet T u ∧ y.1 ∈ omissionSet T u
      symm := ⟨fun _ _ ⟨hne, u, hu, hx, hy⟩ => ⟨hne.symm, u, hu, hy, hx⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hbip : Nonempty ((omissionGraph T).Coloring (Fin 2)) := by
    refine two_matchings_bipartite (omissionGraph T) M1 M2 ?_ ?_ ?_
    · intro u v ⟨hne, z, hz, hu, hv⟩
      rcases hz with hzd | hzu
      · exact Or.inl ⟨hne, z, hzd, hu, hv⟩
      · exact Or.inr ⟨hne, z, hzu, hu, hv⟩
    · intro u v w ⟨huv, d1, hd1, hu1, hv1⟩ ⟨huw, d2, hd2, hu2, hw2⟩
      exact Subtype.ext (hL u.1 u.2 v.1 v.2 w.1 w.2
        (fun h => huv (Subtype.ext h)) (fun h => huw (Subtype.ext h))
        ⟨d1, hd1, hu1, hv1⟩ ⟨d2, hd2, hu2, hw2⟩)
    · intro u v w ⟨huv, u1, hu1, hxu1, hvu1⟩ ⟨huw, u2, hu2, hxu2, hwu2⟩
      exact Subtype.ext (hU u.1 u.2 v.1 v.2 w.1 w.2
        (fun h => huv (Subtype.ext h)) (fun h => huw (Subtype.ext h))
        ⟨u1, hu1, hxu1, hvu1⟩ ⟨u2, hu2, hxu2, hwu2⟩)
  exact bipartite_seven_balance hT hcard hbip

end OmissionRamseyCorollaries

end DesignatedAntichainBalance
