import MathProofs.Sheehan.EightCutParity
import MathProofs.Sheehan.FourCutSwitching

/-!
# Comparing two completions of the same shore

For a 2+2 split the two internal edge sets are complementary. They
determine the two cycles as soon as the artificial edges are specified.
We count the splits by the internal set on the first block, even for
coincident ports. Changing the artificial pairing there preserves this
count if every available cover avoids both artificial pairings.
-/

namespace Sheehan.EightCutCert

open Finset Multigraph EightCutParity
open scoped Classical

abbrev PortPair := Sym2 (Fin 8)
abbrev Block := Fin 4 ↪ Fin 8

/-- A completion with two specified blocks and the two artificial edges
on the first block. The embeddings distinguish labels, even at one vertex. -/
structure Cell (M : PerfMatch 8) (ι κ : Block) (L K : PerfMatch 4) (e f : PortPair) : Prop where
  left : ∀ k, M.mate (ι k) = ι (L.mate k)
  right : ∀ k, M.mate (κ k) = κ (K.mate k)
  sep : ∀ a b, ι a ≠ κ b
  all : ∀ v, (∃ a, ι a = v) ∨ ∃ b, κ b = v
  labels : L.pairs.image (Sym2.map ι) = {e, f}
  ne : e ≠ f

namespace Cell

variable {M : PerfMatch 8} {ι κ : Block} {L K : PerfMatch 4} {e f : PortPair}

private abbrev Cap (M : PerfMatch 8) := {g // g ∈ M.pairs}

private def caps (M : PerfMatch 8) (ι : Block) : Finset (Cap M) :=
  univ.image fun k => ⟨s(ι k, M.mate (ι k)), mem_image_of_mem _ (mem_univ _)⟩

lemma mem_labels (h : Cell M ι κ L K e f) {g : PortPair} (hg : g = e ∨ g = f) :
    g ∈ M.pairs := by
  have ht : g ∈ L.pairs.image (Sym2.map ι) := by rw [h.labels]; simpa using hg
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  obtain ⟨k, _, rfl⟩ := mem_image.mp hx
  exact (M.mem_pairs_iff _ _).mpr (h.left k)

private lemma in_left (h : Cell M ι κ L K e f) (a : Cap M) :
    a ∈ caps M ι ↔ a.val = e ∨ a.val = f := by
  have ht : a.val ∈ L.pairs.image (Sym2.map ι) ↔ a.val = e ∨ a.val = f := by
    rw [h.labels, mem_insert, mem_singleton]
  rw [← ht, caps, mem_image]
  simp only [mem_univ, true_and, h.left, PerfMatch.pairs,
    mem_image, Sym2.map_mk, exists_exists_eq_and]
  exact exists_congr fun _ => Subtype.ext_iff

private lemma in_right (h : Cell M ι κ L K e f) (a : Cap M) :
    a ∈ caps M κ ↔ a ∉ caps M ι := by
  constructor
  · intro hr hl
    obtain ⟨i, _, hi⟩ := mem_image.mp hl
    obtain ⟨j, _, hj⟩ := mem_image.mp hr
    have heq : s(ι i, M.mate (ι i)) = s(κ j, M.mate (κ j)) :=
      congrArg Subtype.val (hi.trans hj.symm)
    rw [h.right] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact h.sep i j h₁
    · exact h.sep i _ h₁
  · intro hn
    obtain ⟨v, _, hv⟩ := mem_image.mp a.property
    rcases h.all v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (hn (mem_image.mpr ⟨i, mem_univ _, Subtype.ext hv⟩)).elim
    · exact mem_image.mpr ⟨j, mem_univ _, Subtype.ext hv⟩

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def addCaps (M : PerfMatch 8) (ι : Block) (S : Finset E) :
    Finset (Sum E (Cap M)) :=
  S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (caps M ι).map ⟨Sum.inr, Sum.inr_injective⟩

omit [Fintype E] in
@[simp] private lemma inl_add (x : E) (S : Finset E) :
    Sum.inl x ∈ addCaps M ι S ↔ x ∈ S := by simp [addCaps]

omit [Fintype E] in
@[simp] private lemma inr_add (a : Cap M) (S : Finset E) :
    Sum.inr a ∈ addCaps M ι S ↔ a ∈ caps M ι := by simp [addCaps]

private lemma compl_add (h : Cell M ι κ L K e f) (S : Finset E) :
    addCaps M κ Sᶜ = (addCaps M ι S)ᶜ := by
  ext x
  cases x with
  | inl b => simp
  | inr a => simp [h.in_right a]

/-- A two-path cover that closes to a single cycle under pairing L. -/
def closes (G : Multigraph V E) (p : Fin 8 → V) (ι : Block) (L : PerfMatch 4)
    (S : Finset E) : Prop :=
  ∃ μ : PerfMatch 4, G.IsPathCover (m := 2) (p ∘ ι) μ S ∧ μ ≠ L

omit [Fintype E] in
private lemma closes_iff (G : Multigraph V E) (p : Fin 8 → V) (hf : IsLoopFree p M)
    (hm : ∀ k, M.mate (ι k) = ι (L.mate k)) (S : Finset E) :
    (G.completeSide (m := 4) p M hf).IsHamiltonCycle (addCaps M ι S) ↔ closes G p ι L S := by
  exact (G.completeSide_subset_isPathCover (m := 4) (r := 2) (by decide) p M hf ι L hm S).trans
    (exists_congr fun μ => and_congr_right fun _ => PerfMatch.matchConnected_fin4_iff μ L)

omit [Fintype E] in
private lemma no_loop (G : Multigraph V E) (p : Fin 8 → V) (S : Finset E)
    (hc : closes G p ι L S) (i : Fin 4) : p (ι i) ≠ p (ι (L.mate i)) := by
  obtain ⟨μ, hp, hne⟩ := hc
  intro h
  have ht : μ.mate i = L.mate i := hp.pair_of_coincident (L.ne_self i).symm h
  apply hne
  rcases FourCut.perfMatch4_cases μ with rfl | rfl | rfl <;>
    rcases FourCut.perfMatch4_cases L with rfl | rfl | rfl <;>
    first | rfl | exact False.elim ((by decide : ∀ k, _ ≠ _) i ht)

private noncomputable def inside (G : Multigraph V E) (p : Fin 8 → V) (ι κ : Block)
    (L K : PerfMatch 4) : Finset (Finset E) :=
  univ.filter fun S => closes G p ι L S ∧ closes G p κ K Sᶜ

/-- Counting internal sets avoids any orientation or multiplicity factor.
The left artificial edge distinguishes the first cycle of the unordered pair. -/
private lemma count (h : Cell M ι κ L K e f) (G : Multigraph V E) (p : Fin 8 → V)
    (hf : IsLoopFree p M) :
    (inside G p ι κ L K).card = (twoTwoSplitDecomps G p M hf
      ⟨e, h.mem_labels (.inl rfl)⟩ ⟨f, h.mem_labels (.inr rfl)⟩).card := by
  let a : Cap M := ⟨e, h.mem_labels (.inl rfl)⟩
  let b : Cap M := ⟨f, h.mem_labels (.inr rfl)⟩
  have memL (x : Cap M) (S : Finset E) :
      Sum.inr x ∈ addCaps M ι S ↔ x = a ∨ x = b := by
    rw [inr_add, h.in_left, Subtype.ext_iff, Subtype.ext_iff (a1 := x) (a2 := b)]
  have memR (x : Cap M) (S : Finset E) :
      Sum.inr x ∈ addCaps M κ S ↔ x ≠ a ∧ x ≠ b := by
    rw [inr_add, h.in_right, ← inr_add x S, memL, not_or]
  refine card_bij (fun S _ => s(addCaps M ι S, addCaps M κ Sᶜ)) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hL, hR⟩ := (mem_filter.mp hS).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, _, _, rfl, (memL a S).mpr (.inl rfl),
      (memL b S).mpr (.inr rfl), fun x ha hb => (memR x _).mpr ⟨ha, hb⟩⟩
    refine ⟨?_, ?_, (closes_iff G p hf h.left S).mpr hL,
      (closes_iff G p hf h.right Sᶜ).mpr hR⟩
    · rw [h.compl_add]; exact disjoint_compl_right
    · rw [h.compl_add]; exact sup_compl_eq_top
  · intro S _ T _ heq
    rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
    · ext x
      rw [← inl_add (M := M) (ι := ι) x S, hl, inl_add]
    · have ha := (memL a S).mpr (.inl rfl)
      rw [hl, memR] at ha
      exact (ha.1 rfl).elim
  · intro D hD
    obtain ⟨hd, C, F, rfl, ha, hb, hr⟩ := (mem_filter.mp hD).2
    have ho : (G.completeSide (m := 4) p M hf).IsOrderedHamDecomp C F := hd
    let S : Finset E := univ.filter fun x => Sum.inl x ∈ C
    have hC : addCaps M ι S = C := by
      ext x
      cases x with
      | inl y => simp [S]
      | inr y =>
        rw [memL]
        constructor
        · rintro (rfl | rfl)
          · exact ha
          · exact hb
        · intro hy
          by_contra! hn
          exact disjoint_left.mp ho.1 hy (hr y hn.1 hn.2)
    have hF : addCaps M κ Sᶜ = F := by
      rw [h.compl_add, hC]
      ext x
      rw [mem_compl]
      exact ⟨fun hx => (mem_union.mp (ho.2.1.symm ▸ mem_univ x)).resolve_left hx,
        fun hx hc => disjoint_left.mp ho.1 hc hx⟩
    refine ⟨S, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by rw [hC, hF]⟩
    · rw [← closes_iff G p hf h.left, hC]; exact ho.2.2.1
    · rw [← closes_iff G p hf h.right, hF]; exact ho.2.2.2

private lemma parity (h : Cell M ι κ L K e f) (G : Multigraph V E) (p : Fin 8 → V) :
    extTwoTwoParity G p M e f = decide (Odd (inside G p ι κ L K).card) := by
  by_cases hf : IsLoopFree p M
  · rw [h.count G p hf]
    unfold extTwoTwoParity
    rw [dite_eq_left (show IsLoopFree p M ∧ e ∈ M.pairs ∧ f ∈ M.pairs ∧ e ≠ f from
      ⟨hf, h.mem_labels (.inl rfl), h.mem_labels (.inr rfl), h.ne⟩)]
  · have hempty : inside G p ι κ L K = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hS
      obtain ⟨hl, hr⟩ := (mem_filter.mp hS).2
      apply hf
      intro v
      rcases h.all v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [h.left]; exact no_loop G p S hl i
      · rw [h.right]; exact no_loop G p Sᶜ hr j
    simp [extTwoTwoParity, hf, hempty]

/-- If the block admits only pairing J, exchanging the two other artificial
pairings preserves the 2+2 split parity. This includes the case of no cover. -/
theorem exchange {N : PerfMatch 8} {L' : PerfMatch 4} {e' f' : PortPair}
    (h : Cell M ι κ L K e f) (h' : Cell N ι κ L' K e' f')
    (G : Multigraph V E) (p : Fin 8 → V) (J : PerfMatch 4)
    (hj : ∀ μ, HasTwoCoverSupport G p ι μ → μ = J) (hn : J ≠ L) (hn' : J ≠ L') :
    extTwoTwoParity G p M e f = extTwoTwoParity G p N e' f' := by
  have heq : inside G p ι κ L K = inside G p ι κ L' K := by
    ext S
    simp only [inside, mem_filter, mem_univ, true_and]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨μ, hc, _⟩
      exact ⟨μ, hc, (hj μ ⟨S, hc⟩).symm ▸ hn'⟩
    · rintro ⟨μ, hc, _⟩
      exact ⟨μ, hc, (hj μ ⟨S, hc⟩).symm ▸ hn⟩
  rw [h.parity, h'.parity, heq]

end Cell
end Sheehan.EightCutCert
