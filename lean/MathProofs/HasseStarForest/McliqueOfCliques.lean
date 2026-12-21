import Mathlib
import MathProofs.HasseStarForest.PartiteCard

/-!
# From `k`-cliques to multicolored cliques: the factor `k!`

The record passes from the #W[1]-complete problem of counting `k`-cliques to multicolored
clique counting by "$k$ labeled color copies and keeping edges only for adjacent distinct
original vertices", which "converts each $k$-clique into exactly $k!$ multicolored cliques".
`PartiteClique.ofSimpleGraph H k` is that graph: `k` labeled copies of the vertex set of a
simple graph `H`, a vertex coded by its index plus one, and between any two copies exactly the
pairs of distinct adjacent vertices.  The multicolored cliques of that graph are the injective
tuples of pairwise adjacent vertices (`isMClique_ofSimpleGraph_iff`), their images are the
`k`-cliques (`isNClique_image`), and above a fixed $k$-clique they are the enumerations of the
clique by the colors (`fiberEquiv`), of which there are `k!` (`card_fiber`).  Partitioning by
the image (`Finset.card_eq_sum_card_fiberwise`) gives
`mcliqueCount (ofSimpleGraph H k) = k! * kcliqueCount H k` (`mcliqueCount_ofSimpleGraph`), with
`kcliqueCount H k` the number of `k`-cliques of `H` (Mathlib's `SimpleGraph.cliqueFinset` by
`kcliqueCount_eq`).
-/

namespace HasseStarForest.PartiteClique

open scoped BigOperators

section Construction

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The `k`-partite graph of a simple graph `H`: `k` labeled copies of its vertex set, a vertex
coded by its index plus one, and between any two copies the pairs of distinct adjacent
vertices. -/
noncomputable def ofSimpleGraph (H : SimpleGraph V) (k : ℕ) : PartiteGraph k where
  V := fun _ => V
  Vfin := fun _ => inferInstance
  Vdec := fun _ => inferInstance
  code := fun _ v => (Fintype.equivFin V v : ℕ) + 1
  code_pos := fun _ _ => by
    show 0 < (Fintype.equivFin V _ : ℕ) + 1
    omega
  code_inj := fun _ x y h => by
    have h' : ((Fintype.equivFin V x : ℕ) + 1) = (Fintype.equivFin V y : ℕ) + 1 := h
    have h'' : (Fintype.equivFin V x : Fin (Fintype.card V)) = Fintype.equivFin V y :=
      Fin.ext (by omega)
    exact (Fintype.equivFin V).injective h''
  N := Fintype.card V
  code_le := fun _ v => by
    have := (Fintype.equivFin V v).isLt
    show (Fintype.equivFin V v : ℕ) + 1 ≤ Fintype.card V
    omega
  edgeSet := fun _ _ => Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ H.Adj p.1 p.2

/-- The number of $k$-cliques of a simple graph: the $k$-element cliques. -/
noncomputable def kcliqueCount (H : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {s : Finset V // H.IsNClique k s}

theorem mem_edgeSet_iff (H : SimpleGraph V) (k : ℕ) {i j : Fin k} {u v : V} :
    (u, v) ∈ (ofSimpleGraph H k).edgeSet i j ↔ u ≠ v ∧ H.Adj u v := by
  classical
  have h : (ofSimpleGraph H k).edgeSet i j =
      Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ H.Adj p.1 p.2 := rfl
  rw [h]
  simp

/-- A multicolored clique of `ofSimpleGraph H k` is an injective tuple of pairwise adjacent
vertices, and conversely. -/
theorem isMClique_ofSimpleGraph_iff (H : SimpleGraph V) (k : ℕ) {f : ∀ i : Fin k, V} :
    IsMClique (ofSimpleGraph H k) f ↔
      Function.Injective f ∧ ∀ ⦃i j : Fin k⦄, i ≠ j → H.Adj (f i) (f j) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · by_contra hne
      rcases lt_trichotomy i j with hlt | heq | hlt
      · first
        | exact ((mem_edgeSet_iff H k).1 (h i j hlt)).1 hij
        | exact ((mem_edgeSet_iff H k).1 (h j i hlt)).1.symm hij
      · exact hne heq
      · first
        | exact ((mem_edgeSet_iff H k).1 (h i j hlt)).1 hij
        | exact ((mem_edgeSet_iff H k).1 (h j i hlt)).1.symm hij
    · intro i j hij
      rcases lt_trichotomy i j with hlt | heq | hlt
      · first
        | exact ((mem_edgeSet_iff H k).1 (h i j hlt)).2
        | exact ((mem_edgeSet_iff H k).1 (h j i hlt)).2.symm
      · exact absurd heq hij
      · first
        | exact ((mem_edgeSet_iff H k).1 (h i j hlt)).2
        | exact ((mem_edgeSet_iff H k).1 (h j i hlt)).2.symm
  · rintro ⟨hinj, hadj⟩ i j hij
    refine (mem_edgeSet_iff H k).2 ⟨fun he => Fin.ne_of_lt hij (hinj he), hadj (Fin.ne_of_lt hij)⟩

/-- The image of a multicolored clique is a $k$-clique. -/
theorem isNClique_image (H : SimpleGraph V) (k : ℕ) {f : ∀ i : Fin k, V}
    (h : IsMClique (ofSimpleGraph H k) f) : H.IsNClique k (Finset.univ.image f) := by
  obtain ⟨hinj, hadj⟩ := (isMClique_ofSimpleGraph_iff H k).1 h
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isClique_iff]
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    refine hadj ?_
    intro heq
    exact hab (congrArg f heq)
  · rw [Finset.card_image_of_injective _ hinj]
    simp

/-- The colors enumerate the image of a multicolored clique. -/
noncomputable def enumInto (H : SimpleGraph V) (k : ℕ) {f : ∀ i : Fin k, V}
    (h : IsMClique (ofSimpleGraph H k) f) {s : Finset V} (hs : Finset.univ.image f = s) :
    Fin k ≃ {x // x ∈ s} :=
  Equiv.ofBijective
    (fun i => ⟨f i, by
      rw [← hs]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j hij => ((isMClique_ofSimpleGraph_iff H k).1 h).1 (Subtype.mk.inj hij), fun x => by
      have hx : x.1 ∈ Finset.univ.image f := by
        rw [hs]
        exact x.2
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The tuple that an enumeration of a set picks. -/
noncomputable def ofEnum (s : Finset V) (e : Fin k ≃ {x // x ∈ s}) : ∀ i : Fin k, V :=
  fun i => (e i : V)

/-- The tuple of an enumeration of a $k$-clique is a multicolored clique. -/
theorem isMClique_ofEnum (H : SimpleGraph V) (k : ℕ) {s : Finset V} (hs : H.IsNClique k s)
    (e : Fin k ≃ {x // x ∈ s}) : IsMClique (ofSimpleGraph H k) (ofEnum s e) := by
  rw [isMClique_ofSimpleGraph_iff H k]
  have hcl := hs.1
  rw [SimpleGraph.isClique_iff] at hcl
  refine ⟨fun i j hij => e.injective (Subtype.ext hij), fun i j hij => ?_⟩
  exact hcl (e i).2 (e j).2 fun heq => hij (e.injective (Subtype.ext heq))

theorem image_ofEnum (k : ℕ) (s : Finset V) (e : Fin k ≃ {x // x ∈ s}) :
    Finset.univ.image (ofEnum (V := V) s e) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
    rw [← hi]
    exact (e i).2
  · intro hx
    exact Finset.mem_image.2 ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [ofEnum]⟩

/-- The multicolored cliques whose image is the $k$-clique `s` are the enumerations of `s` by
the colors. -/
noncomputable def fiberEquiv (H : SimpleGraph V) (k : ℕ) (s : Finset V) (hs : H.IsNClique k s) :
    {f : ∀ i : Fin k, V // IsMClique (ofSimpleGraph H k) f ∧ Finset.univ.image f = s} ≃
      (Fin k ≃ {x // x ∈ s}) where
  toFun f := enumInto H k f.2.1 f.2.2
  invFun e := ⟨ofEnum s e, isMClique_ofEnum H k hs e, image_ofEnum k s e⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Equiv.ext fun _ => rfl

/-- There are $k!$ multicolored cliques above a $k$-clique. -/
theorem card_fiber (H : SimpleGraph V) (k : ℕ) {s : Finset V} (hs : H.IsNClique k s) :
    Nat.card {f : ∀ i : Fin k, V // IsMClique (ofSimpleGraph H k) f ∧ Finset.univ.image f = s} =
      k.factorial := by
  classical
  rw [Nat.card_congr (fiberEquiv H k s hs)]
  have hcard : Fintype.card {x // x ∈ s} = k := by
    rw [Fintype.card_coe]
    exact hs.2
  have hn : Nat.card {x // x ∈ s} = k := by
    rw [Nat.card_eq_fintype_card]
    exact hcard
  rw [Nat.card_eq_fintype_card (α := Fin k ≃ {x // x ∈ s}),
    Fintype.card_equiv ((Fintype.equivFinOfCardEq hcard).symm : Fin k ≃ {x // x ∈ s}),
    Fintype.card_fin]

/-- `kcliqueCount` is the size of Mathlib's finset of $k$-cliques. -/
theorem kcliqueCount_eq (H : SimpleGraph V) (k : ℕ) [DecidableRel H.Adj] :
    kcliqueCount H k = (H.cliqueFinset k).card := by
  rw [kcliqueCount,
    Nat.card_congr (Equiv.subtypeEquivRight (p := fun s : Finset V => H.IsNClique k s)
      (q := fun s : Finset V => s ∈ H.cliqueFinset k) fun s => (SimpleGraph.mem_cliqueFinset_iff).symm),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **The passage from $k$-cliques to multicolored cliques.**  The multicolored cliques of the
$k$-partite graph of `H` are the $k$-cliques of `H` with their vertices ordered by the colors:
$k!$ per clique. -/
theorem mcliqueCount_ofSimpleGraph (H : SimpleGraph V) (k : ℕ) :
    mcliqueCount (ofSimpleGraph H k) = k.factorial * kcliqueCount H k := by
  classical
  rw [← mcliqueCount_card, kcliqueCount_eq H k]
  calc
    (mcliques (ofSimpleGraph H k)).card = ∑ s ∈ H.cliqueFinset k,
        Finset.card ((mcliques (ofSimpleGraph H k)).filter fun a => Finset.univ.image a = s) :=
      Finset.card_eq_sum_card_fiberwise fun x hx =>
        SimpleGraph.mem_cliqueFinset_iff.2 (isNClique_image H k (mem_mcliques.1 hx))
    _ = ∑ _s ∈ H.cliqueFinset k, k.factorial := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hcard := card_fiber H k (SimpleGraph.mem_cliqueFinset_iff.1 hs)
      calc
        Finset.card ((mcliques (ofSimpleGraph H k)).filter fun a => Finset.univ.image a = s) =
            Nat.card {x // x ∈ (mcliques (ofSimpleGraph H k)).filter
              fun a => Finset.univ.image a = s} :=
          (Nat.card_eq_fintype_card).symm.trans (by rw [Fintype.card_coe])
        _ = Nat.card {f : Fin k → V //
              IsMClique (ofSimpleGraph H k) f ∧ Finset.univ.image f = s} :=
          Nat.card_congr (Equiv.subtypeEquivRight
            (p := fun x : Fin k → V => x ∈ (mcliques (ofSimpleGraph H k)).filter
              fun a => Finset.univ.image a = s)
            (q := fun f : Fin k → V => IsMClique (ofSimpleGraph H k) f ∧ Finset.univ.image f = s)
            fun x => ⟨fun hx => ⟨mem_mcliques.1 (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩,
              fun hx => Finset.mem_filter.2 ⟨mem_mcliques.2 hx.1, hx.2⟩⟩)
        _ = k.factorial := hcard
    _ = k.factorial * (H.cliqueFinset k).card := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← Fintype.card_coe (H.cliqueFinset k)]
      ring

end Construction

end HasseStarForest.PartiteClique
