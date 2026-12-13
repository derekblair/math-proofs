import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import MathProofs.FranklHeightSix.Basic

/-!
# Union-closed height and VC-dimension Sauer–Shelah bound

Ports `research/reports/2026-11-29-frankl-height-six/frankl-vc-height-sauer-shelah.lean`
to the repository Lean 4.35 / Mathlib pin and extends it to arbitrary finite ground sets
`U` (without requiring `[Fintype α]`), yielding a direct Sauer–Shelah size upper bound
for any `FranklHeightSix.Counterexample h F`.
-/

namespace FranklHeightSixRestrictions

open Finset

variable {α : Type*} [DecidableEq α]

/-- Lift a shattered Boolean lattice monotonically into its union-closed family. -/
theorem lifts_shattered {F : Finset (Finset α)} {s : Finset α}
    (huc : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ∪ b ∈ F)
    (hs : F.Shatters s) :
    ∃ g : Finset α → Finset α,
      (∀ t ⊆ s, g t ∈ F ∧ s ∩ g t = t) ∧ Monotone g := by
  classical
  obtain ⟨e, he, hie⟩ := hs (empty_subset s)
  have hh (x : α) : ∃ r : Finset α, x ∈ s → r ∈ F ∧ s ∩ r = {x} := by
    by_cases h : x ∈ s
    · obtain ⟨r, hr, hir⟩ := hs (singleton_subset_iff.mpr h)
      exact ⟨r, fun _ => ⟨hr, hir⟩⟩
    · exact ⟨∅, fun hd => False.elim (h hd)⟩
  choose r hr using hh
  let g (t : Finset α) := e ∪ t.biUnion r
  have wipe (t : Finset α) : t ⊆ s → g t ∈ F ∧ s ∩ g t = t := by
    induction t using Finset.induction_on with
    | empty => simpa [g] using And.intro he hie
    | @insert x t hxt ih =>
      intro hsub
      have hx : x ∈ s := hsub (mem_insert_self _ _)
      have ht : t ⊆ s := subset_trans (subset_insert _ _) hsub
      have hg : g (insert x t) = r x ∪ g t := by
        simp only [g, biUnion_insert]
        ac_rfl
      rw [hg]
      obtain ⟨htF, htrace⟩ := ih ht
      exact ⟨huc (hr x hx).1 htF, by
        rw [inter_union_distrib_left, (hr x hx).2, htrace, singleton_union]⟩
  refine ⟨g, wipe, ?_⟩
  intro a b hab
  change e ∪ a.biUnion r ⊆ e ∪ b.biUnion r
  exact union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ hab)

/-- Every set `s` shattered by a union-closed family `F` yields a strict inclusion chain
in `F` of length `|s| + 1`. -/
theorem shattered_chain {F : Finset (Finset α)} {s : Finset α}
    (huc : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ∪ b ∈ F)
    (hs : F.Shatters s) :
    ∃ z : Fin (s.card + 1) → Finset α, StrictMono z ∧ ∀ i, z i ∈ F := by
  classical
  obtain ⟨g, hg, hgmono⟩ := lifts_shattered huc hs
  let e : {x // x ∈ s} ≃ Fin s.card :=
    (Fintype.equivFin {x // x ∈ s}).trans (finCongr (by simp))
  let init (i : Fin (s.card + 1)) : Finset α :=
    s.filter (fun x => if hx : x ∈ s then (e ⟨x, hx⟩).val < i.val else False)
  have sub (i) : init i ⊆ s := filter_subset _ _
  have trace (i x) (hx : x ∈ s) :
      x ∈ init i ↔ (e ⟨x, hx⟩).val < i.val := by
    simp [init, hx]
  refine ⟨g ∘ init, ?_, fun i => (hg _ (sub i)).1⟩
  intro i j hij
  change g (init i) < g (init j)
  have hij' : i.val < j.val := hij
  have hsub : init i ⊆ init j := by
    intro x hxi
    have hx := sub i hxi
    exact (trace j x hx).2 (lt_trans ((trace i x hx).1 hxi) hij')
  apply lt_of_le_of_ne (hgmono hsub)
  intro heq
  have hi : i.val < s.card := by
    have hj := j.isLt
    omega
  let xi := e.symm ⟨i.val, hi⟩
  have hr : (e xi).val = i.val := by simp [xi]
  have hjx : xi.val ∈ init j := (trace j _ xi.property).2 (by simpa [hr] using hij')
  have hix : xi.val ∉ init i := fun h => (lt_irrefl i.val) (by
    have hstrict := (trace i _ xi.property).1 h
    exact hr ▸ hstrict)
  apply hix
  rwa [show init i = init j by rw [← (hg _ (sub i)).2, heq, (hg _ (sub j)).2]]

/-- Sauer–Shelah size upper bound on an arbitrary finite ground set `U`: any union-closed
family `F ⊆ 𝒫(U)` of inclusion height at most `h` has at most `∑_{i < h} C(|U|, i)` members. -/
theorem card_bound_on_ground (F : Finset (Finset α)) (U : Finset α) (h : ℕ)
    (hU : ∀ A ∈ F, A ⊆ U)
    (huc : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ∪ b ∈ F)
    (height : ∀ (m : ℕ) (z : Fin m → Finset α),
      StrictMono z → (∀ i, z i ∈ F) → m ≤ h) :
    F.card ≤ ∑ i ∈ range h, U.card.choose i := by
  have hsub : F.shatterer ⊆ (range h).biUnion (fun i => U.powersetCard i) := by
    intro t ht
    have ht' : F.Shatters t := mem_shatterer.1 ht
    obtain ⟨A, hAF, hAt⟩ := ht' (Subset.refl t)
    have htU : t ⊆ U := by
      intro x hx
      have hxin : x ∈ t ∩ A := hAt.symm ▸ hx
      exact hU A hAF (mem_inter.1 hxin).2
    obtain ⟨z, hmono, hz⟩ := shattered_chain huc ht'
    have htcard : t.card + 1 ≤ h := height _ z hmono hz
    exact mem_biUnion.2 ⟨t.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨htU, rfl⟩⟩
  calc F.card
      ≤ F.shatterer.card := card_le_card_shatterer F
    _ ≤ ((range h).biUnion (fun i => U.powersetCard i)).card := card_le_card hsub
    _ ≤ ∑ i ∈ range h, (U.powersetCard i).card := card_biUnion_le
    _ = ∑ i ∈ range h, U.card.choose i := by
        refine sum_congr rfl fun i _ => card_powersetCard i U

/-- Original `[Fintype α]` form of the union-closed Sauer–Shelah height bound. -/
theorem card_bound [Fintype α] (F : Finset (Finset α)) (h : ℕ)
    (huc : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ∪ b ∈ F)
    (height : ∀ (m : ℕ) (z : Fin m → Finset α),
      StrictMono z → (∀ i, z i ∈ F) → m ≤ h) :
    F.card ≤ ∑ i ∈ range h, (Fintype.card α).choose i := by
  simpa [card_univ] using card_bound_on_ground F Finset.univ h (fun _ _ => subset_univ _) huc height

/-- Direct Sauer–Shelah size upper bound for any `FranklHeightSix.Counterexample h F`
(in particular `|F| ≤ ∑_{i < 6} C(n, i)` at height six). -/
theorem counterexample_card_le_sauer_shelah {h : ℕ} {F : Finset (Finset α)}
    (hF : FranklHeightSix.Counterexample h F) :
    F.card ≤ ∑ i ∈ range h, (FranklHeightSix.ground F).card.choose i := by
  refine card_bound_on_ground F (FranklHeightSix.ground F) h
    (fun A hA => FranklHeightSix.subset_ground hA)
    (fun _ _ ha hb => hF.closed _ ha _ hb) ?_
  intro m z hmono hz
  let C : Finset (Finset α) := Finset.univ.image z
  have hCsub : C ⊆ F := by
    intro A hA
    rcases mem_image.1 hA with ⟨i, _, rfl⟩
    exact hz i
  have hChain : IsChain (· ⊆ ·) (C : Set (Finset α)) := by
    intro A hA B hB _
    rcases mem_image.1 hA with ⟨i, _, rfl⟩
    rcases mem_image.1 hB with ⟨j, _, rfl⟩
    rcases le_total i j with hij | hji
    · exact Or.inl (hmono.monotone hij)
    · exact Or.inr (hmono.monotone hji)
  have hCcard : C.card = m := by
    rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
  simpa [hCcard] using hF.height C hCsub hChain

end FranklHeightSixRestrictions
