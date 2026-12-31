import MathProofs.HasseJump.BagGuideBudget

/-! # The calls of the guide search

A call of the guide search works on a current set `U` containing a boundary `B` of
at most `4t` names. A call on at most `4t+1` names is terminal and is one bag.
Otherwise the boundary is padded to `4t+1` marks, a test succeeds with a set `S`, and
every residual component of `S` whose boundary `(D ∩ W) ∪ S` has at most `4t` names
becomes a child call on `D ∪ S`, in the graph induced on that set. Components with
more names, the private leaves of the second test, are not recursed into.

The interiors `D \ W` of the children are disjoint subsets of `U \ W`, and the marks
`W \ B` padded to the boundary lie in `U \ B` off every interior. So the number of
nonterminal calls of a tree is at most the size `|U \ B|` of the first interior, and
every call has at most `|U|` children. The layout promise passes to the children,
since restricting the blocks of a layout to a subset keeps every cover.

A tree of calls confines its leaves when every residual component that a call does not
recurse into has at most `p` vertices and lies inside the current set (`Call.Confined`).
The search from a layout produces such a tree, and the guide is recovered from it.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W S X E U' D : Area n} {t p : ℕ}

/-- Restricting a guarded region to a subset keeps its cover, in the induced graph. -/
theorem Guards.restrict (g : Guards G E X) (U' : Area n) :
    Guards (Detour.induced G U') (E ∩ U') X := by
  intro u hu v hv e
  obtain ⟨hE, _⟩ := mem_inter.mp hu
  exact g u hE v (fun h => hv (mem_inter.mpr ⟨h, (induced_iff.mp e).2.1⟩)) (induced_iff.mp e).2.2

theorem Thin.restrict (thin : Thin G t E) (U' : Area n) :
    Thin (Detour.induced G U') t (E ∩ U') := by
  obtain ⟨X, g, size⟩ := thin
  exact ⟨X, Guards.restrict g U', size⟩

/-- A layout is a layout for any larger family of blocks. -/
theorem Layout.mono {L L' : Finset (Area n)} {D : Area n} (layout : Layout G t L D)
    (sub : L ⊆ L') : Layout G t L' D := by
  induction layout with
  | leaf m => exact .leaf (sub m)
  | fork ha hb _ _ ihl ihr => exact .fork ha hb ihl ihr

/-- The layout promise passes to induced subgraphs by restriction: the blocks of a
layout of `D`, cut down to `U'`, form a layout of `D ∩ U'` in the graph induced on
`U'`, and keep their size bound. -/
theorem Layout.restrict {L : Finset (Area n)} {D : Area n} (layout : Layout G t L D)
    (blocks : ∀ C ∈ L, C.card ≤ p) :
    ∃ L' : Finset (Area n), (∀ C ∈ L', C.card ≤ p) ∧ Layout (Detour.induced G U') t L' (D ∩ U') := by
  induction layout with
  | @leaf C m =>
    refine ⟨{C ∩ U'}, ?_, .leaf (mem_singleton_self _)⟩
    intro F hF
    have eq : F = C ∩ U' := mem_singleton.mp hF
    subst eq
    exact (card_le_card (show C ∩ U' ⊆ C from fun x hx => (mem_inter.mp hx).1)).trans (blocks C m)
  | @fork A B ha hb _ _ ihl ihr =>
    obtain ⟨Ll, bl, ll⟩ := ihl
    obtain ⟨Lr, br, rr⟩ := ihr
    have cut : (A ∪ B) ∩ U' = (A ∩ U') ∪ (B ∩ U') := by
      ext x
      simp only [mem_inter, mem_union]
      tauto
    have tree : Layout (Detour.induced G U') t (Ll ∪ Lr) ((A ∪ B) ∩ U') := by
      rw [cut]
      exact .fork (Thin.restrict ha U') (Thin.restrict hb U') (Layout.mono ll subset_union_left)
        (Layout.mono rr subset_union_right)
    exact ⟨Ll ∪ Lr, fun C hC => (mem_union.mp hC).elim (bl C) (br C), tree⟩

/-- A call of the guide search on `U` with boundary `B`, in the current graph `G`.
A terminal call is one bag. A nonterminal call pads `B` to `4t+1` marks `W`, a test
succeeds with a set `S` of at most `t` names inside `U`, and the components in `comps`
are residual components of `S` at names of `U` whose boundaries fit, one child call
each, in the graph induced on the component with `S`. -/
inductive Call (t p : ℕ) : (Fin n → Fin n → Bool) → Area n → Area n → Type where
  | single {G U B} (small : U.card ≤ 4*t+1) : Call t p G U B
  | split {G U B} (big : 4*t+1 < U.card) (W S : Area n) (pad : B ⊆ W)
      (marks : W.card = 4*t+1) (inside : W ⊆ U) (test : First G W t ∨ Second G W t p)
      (size : S.card ≤ t) (insideS : S ⊆ U) (comps : Finset (Area n))
      (apart : ∀ D ∈ comps, ∀ E ∈ comps, D ≠ E → Disjoint D E)
      (shape : ∀ D ∈ comps, ∃ v ∈ U \ S, D = sideOf G univ S v)
      (within : ∀ D ∈ comps, D ⊆ U) (fits : ∀ D ∈ comps, ((D ∩ W) ∪ S).card ≤ 4*t)
      (kids : ∀ D ∈ comps, Call t p (Detour.induced G (D ∪ S)) (D ∪ S) ((D ∩ W) ∪ S)) :
      Call t p G U B

/-- A tree of calls confines its leaves: every residual component of the set of a
nonterminal call that the call does not recurse into has at most `p` vertices and lies
inside the current set, and the children confine their leaves. -/
def Call.Confined {G : Fin n → Fin n → Bool} {U B : Area n} : Call t p G U B → Prop
  | .single _ => True
  | .split _ _ S _ _ _ _ _ _ comps _ _ _ _ kids =>
      (∀ v ∈ U \ S, sideOf G univ S v ∉ comps →
        (sideOf G univ S v).card ≤ p ∧ sideOf G univ S v ⊆ U) ∧
      ∀ D ∈ comps.attach, (kids D.1 D.2).Confined

/-- The number of nonterminal calls of a tree of calls. -/
def Call.count {G : Fin n → Fin n → Bool} {U B : Area n} : Call t p G U B → ℕ
  | .single _ => 0
  | .split _ _ _ _ _ _ _ _ _ comps _ _ _ _ kids => 1 + ∑ E ∈ comps.attach, (kids E.1 E.2).count

/-- The components a call recurses into. -/
def Call.children {G : Fin n → Fin n → Bool} {U B : Area n} : Call t p G U B → Finset (Area n)
  | .single _ => ∅
  | .split _ _ _ _ _ _ _ _ _ comps _ _ _ _ _ => comps

/-- The interior of a child on the component `D` is `D \ W`: the component off the
marks of the parent. -/
theorem child_interior (hD : Disjoint D S) : (D ∪ S) \ ((D ∩ W) ∪ S) = D \ W := by
  ext x
  by_cases hxD : x ∈ D
  · by_cases hxW : x ∈ W
    · simp [hxD, hxW]
    · simp [hxD, hxW, fun h : x ∈ S => disjoint_left.mp hD hxD h]
  · simp [hxD]

/-- The sizes of pairwise disjoint sets sum to the size of their union. -/
theorem sum_card_biUnion {comps : Finset (Area n)} (f : Area n → Area n)
    (apart : ∀ D ∈ comps, ∀ E ∈ comps, D ≠ E → Disjoint (f D) (f E)) :
    ∑ D ∈ comps, (f D).card = (comps.biUnion f).card := by
  induction comps using Finset.induction_on with
  | empty => simp
  | insert D comps hD ih =>
    have rest : ∀ F ∈ comps, ∀ E ∈ comps, F ≠ E → Disjoint (f F) (f E) := by
      intro F hF E hE ne
      exact apart F (mem_insert_of_mem hF) E (mem_insert_of_mem hE) ne
    have disj : Disjoint (f D) (comps.biUnion f) :=
      disjoint_right.mpr fun a ha => by
        obtain ⟨E, hE, haE⟩ := mem_biUnion.mp ha
        exact fun h => disjoint_left.mp (apart D (mem_insert_self _ _) E (mem_insert_of_mem hE)
          (fun h => hD (h ▸ hE))) h haE
    rw [biUnion_insert, sum_insert hD, card_union_of_disjoint disj, ih rest]

/-- The number of nonterminal calls of a tree on `U` with a boundary `B` inside `U`
of at most `4t` names is at most the size of the first interior. -/
theorem Call.bound {G : Fin n → Fin n → Bool} {U B : Area n} (c : Call t p G U B)
    (sub : B ⊆ U) (size : B.card ≤ 4*t) : c.count ≤ (U \ B).card := by
  induction c with
  | single _ => simp [Call.count]
  | @split G U B big W S pad marks inside test size insideS comps apart shape within fits kids ih =>
    simp only [Call.count]
    have inner : ∀ E : Area n, ∀ hE : E ∈ comps, (kids E hE).count ≤ (E \ W).card := by
      intro E hE
      obtain ⟨v, hv, hside⟩ := shape E hE
      have off : Disjoint E S := by
        rw [hside]
        refine disjoint_right.mpr fun x hxS hxE => ?_
        exact (mem_sdiff.mp (sideOf_subset G _ v hxE)).2 hxS
      have ihE := ih E hE (fun x hx => (mem_union.mp hx).elim
        (fun h => mem_union_left _ (mem_inter.mp h).1) (mem_union_right _)) (fits E hE)
      rwa [child_interior off] at ihE
    have parts : ∀ F ∈ comps, ∀ E ∈ comps, F ≠ E → Disjoint (F \ W) (E \ W) := by
      intro F hF E hE ne
      exact ((apart F hF E hE ne).mono Finset.sdiff_subset Finset.sdiff_subset)
    have sum : ∑ E ∈ comps.attach, (kids E.1 E.2).count ≤
        (comps.biUnion (fun E => E \ W)).card := by
      calc
        _ ≤ ∑ E ∈ comps.attach, (E.1 \ W).card :=
          Finset.sum_le_sum fun E hE => inner E.1 E.2
        _ = (comps.biUnion (fun E => E \ W)).card := by
          rw [Finset.sum_attach comps (fun E : Area n => (E \ W).card)]
          exact sum_card_biUnion _ parts
    have union : ((W \ B) ∪ comps.biUnion (fun E => E \ W)).card =
        (W \ B).card + (comps.biUnion (fun E => E \ W)).card := by
      rw [card_union_of_disjoint]
      refine disjoint_right.mpr fun a ha => ?_
      obtain ⟨E, hE, haE⟩ := mem_biUnion.mp ha
      exact fun h => (mem_sdiff.mp haE).2 (mem_sdiff.mp h).1
    have below : (W \ B) ∪ comps.biUnion (fun E => E \ W) ⊆ U \ B := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_sdiff.mpr ⟨inside (mem_sdiff.mp h |>.1), (mem_sdiff.mp h).2⟩
      · obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp h
        exact mem_sdiff.mpr ⟨within E hE (mem_sdiff.mp hxE |>.1),
          fun hB => (mem_sdiff.mp hxE).2 (pad hB)⟩
    have fresh : 1 ≤ (W \ B).card := by
      have split := card_sdiff_add_card_inter W B
      rw [inter_eq_right.2 pad] at split
      have le := card_le_card pad
      omega
    have total := card_le_card below
    omega

/-- Every call has at most `|U|` children. -/
theorem Call.children_bound {G : Fin n → Fin n → Bool} {U B : Area n} (c : Call t p G U B) :
    c.children.card ≤ U.card := by
  cases c with
  | single _ => simp [Call.children]
  | @split _ U _ big W S pad marks inside test size insideS comps apart shape within fits kids =>
    have nonempty : ∀ F : Area n, F ∈ comps → ∃ x : Fin n, x ∈ F := by
      intro F hF
      obtain ⟨v, hv, hside⟩ := shape F hF
      have mem : v ∈ F := by
        rw [hside]
        exact Detour.mem_sideOf.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩, Or.inl rfl⟩
      exact ⟨v, mem⟩
    let g : {x : Area n // x ∈ comps} → Fin n := fun F => Classical.choose (nonempty F.1 F.2)
    have ginj : Function.Injective g := by
      intro a b eq
      by_contra ne
      have diff : a.1 ≠ b.1 := fun h => ne (Subtype.ext h)
      have same : g a ∈ a.1 ∩ b.1 :=
        mem_inter.mpr ⟨Classical.choose_spec (nonempty a.1 a.2),
          by rw [eq]; exact Classical.choose_spec (nonempty b.1 b.2)⟩
      exact disjoint_left.mp (apart a.1 a.2 b.1 b.2 diff) (mem_inter.mp same).1 (mem_inter.mp same).2
    let h : {x : Area n // x ∈ comps} → {x : Fin n // x ∈ U} := fun F =>
      ⟨g F, within F.1 F.2 (Classical.choose_spec (nonempty F.1 F.2))⟩
    have hinj : Function.Injective h := fun a b eq => ginj (congrArg Subtype.val eq)
    calc
      comps.card = Fintype.card {x : Area n // x ∈ comps} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card {x : Fin n // x ∈ U} := Fintype.card_le_of_injective _ hinj
      _ = U.card := Fintype.card_coe _

end HasseJump.Frontier.Detour.Guide
