import MathProofs.NestedThreshold.Layout
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Placements: positions on sites, privacy and recovery

A `Placement` puts four domains' local positions on a finite set `S` of sites. Domain `i`
has threshold `k i` and one position on each site of `P i`, so each site holds at most one
position per domain. The access conditions of the model in `FRONTIER.md`:

* a set `X` of sites **reconstructs** domain `i` when it holds `k i` of its positions;
* `Private c`: one fully disclosed domain `d` plus `c` disclosed sites `X` never reach the
  outer threshold of three of four, that is, `X` never reconstructs two domains other
  than `d`;
* `Recoverable f`: after the outage of one domain `d` and of `f` sites `F`, the three other
  domains are reconstructed from the surviving sites.

A domain event touches only that domain's share; a site event touches every position on the
site. `valid_iff` is the counting half of the preprint's model reduction (Proposition 2.6):
validity holds exactly when the thresholds are positive, `k i + f ≤ #(P i)`, and every pair
satisfies `c + 1 ≤ k i + k j - min #(P i ∩ P j) (min (k i) (k j))`. The other half is the
stated modelling step: with perfect local threshold schemes, independent randomness and a
perfect outer scheme, these access conditions are exactly distributional privacy and recovery.

`Placement.layout` counts the sites of each type, and `Layout.placement` realizes a layout,
with `placement_layout` showing the round trip; so valid placements and admissible layouts
(`Placement.layout_admissible`) give the same capsule and site counts.
-/

namespace NestedThreshold

open Finset

/-- Four domains' positions on the sites `S`: domain `i` has threshold `k i` and one position
on each site of `P i`. -/
structure Placement (S : Type*) where
  k : Fin 4 → ℕ
  P : Fin 4 → Finset S

namespace Placement

section Access

variable {S : Type*} [DecidableEq S] (A : Placement S)

/-- The positions of domain `i` on the sites `X` reconstruct its share. -/
def Reads (X : Finset S) (i : Fin 4) : Prop := A.k i ≤ (X ∩ A.P i).card

/-- Privacy against one fully disclosed domain `d` plus `c` disclosed sites `X`, with an outer
threshold of three of four: `X` never reconstructs two domains other than `d`. -/
def Private (c : ℕ) : Prop :=
  ∀ d : Fin 4, ∀ X : Finset S, X.card ≤ c →
    ∀ i j, i ≠ j → i ≠ d → j ≠ d → ¬ (A.Reads X i ∧ A.Reads X j)

/-- The number of capsule positions. -/
def capsules : ℕ := ∑ i, (A.P i).card

/-- With four domains, privacy is a condition on every pair. -/
theorem private_iff (c : ℕ) : A.Private c ↔
    ∀ i j, i ≠ j → ∀ X : Finset S, X.card ≤ c → ¬ (A.Reads X i ∧ A.Reads X j) := by
  refine ⟨fun h i j hij X hX => ?_, fun h d X hX i j hij _ _ => h i j hij X hX⟩
  obtain ⟨d, hi, hj⟩ : ∃ d : Fin 4, i ≠ d ∧ j ≠ d := by revert i j; decide
  exact h d X hX i j hij hi hj

/-- Two domains `i ≠ j` are never both reconstructed from `c` sites exactly when
`c + 1 ≤ k i + k j - min #(P i ∩ P j) (min (k i) (k j))`: the right side less one is the
least number of sites holding `k i` positions of `i` and `k j` of `j`. -/
theorem pair_iff {c : ℕ} (i j : Fin 4) (hi : A.k i ≤ (A.P i).card)
    (hj : A.k j ≤ (A.P j).card) :
    (∀ X : Finset S, X.card ≤ c → ¬ (A.Reads X i ∧ A.Reads X j)) ↔
      c + 1 ≤ A.k i + A.k j - min (A.P i ∩ A.P j).card (min (A.k i) (A.k j)) := by
  constructor
  · intro h
    by_contra hlt
    -- `m` shared sites, then `k i - m` more of `i` and `k j - m` more of `j`
    obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq (s := A.P i ∩ A.P j)
      (n := min (A.P i ∩ A.P j).card (min (A.k i) (A.k j))) (min_le_left _ _)
    have hYi : Y ⊆ A.P i := hY.trans inter_subset_left
    have hYj : Y ⊆ A.P j := hY.trans inter_subset_right
    obtain ⟨Zi, hZi, hZic⟩ := exists_subset_card_eq (s := A.P i \ Y)
      (n := A.k i - Y.card) (by rw [card_sdiff_of_subset hYi]; omega)
    obtain ⟨Zj, hZj, hZjc⟩ := exists_subset_card_eq (s := A.P j \ Y)
      (n := A.k j - Y.card) (by rw [card_sdiff_of_subset hYj]; omega)
    have reads {Z : Finset S} {l : Fin 4} (hYl : Y ⊆ A.P l) (hZ : Z ⊆ A.P l \ Y)
        (hZc : Z.card = A.k l - Y.card) (hl : Y.card ≤ A.k l) (sub : Y ∪ Z ⊆ Y ∪ Zi ∪ Zj) :
        A.Reads (Y ∪ Zi ∪ Zj) l := by
      have hdisj : Disjoint Y Z := disjoint_of_subset_right hZ disjoint_sdiff
      have hsub : Y ∪ Z ⊆ (Y ∪ Zi ∪ Zj) ∩ A.P l :=
        subset_inter sub (union_subset hYl (hZ.trans sdiff_subset))
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj] at this
      rw [Reads]
      omega
    refine h (Y ∪ Zi ∪ Zj) ?_ ⟨reads hYi hZi hZic (by omega) ?_, reads hYj hZj hZjc (by omega) ?_⟩
    · have h1 := card_union_le (Y ∪ Zi) Zj
      have h2 := card_union_le Y Zi
      omega
    · exact subset_union_left
    · exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  · rintro h X hX ⟨hri, hrj⟩
    rw [Reads] at hri hrj
    have e1 := card_union_add_card_inter (X ∩ A.P i) (X ∩ A.P j)
    have e2 : (X ∩ A.P i ∪ X ∩ A.P j).card ≤ X.card :=
      card_le_card (union_subset inter_subset_left inter_subset_left)
    have e3 : (X ∩ A.P i ∩ (X ∩ A.P j)).card ≤ (A.P i ∩ A.P j).card :=
      card_le_card (inter_subset_inter inter_subset_right inter_subset_right)
    have e4 : (X ∩ A.P i ∩ (X ∩ A.P j)).card ≤ (X ∩ A.P i).card := card_le_card inter_subset_left
    have e5 : (X ∩ A.P i ∩ (X ∩ A.P j)).card ≤ (X ∩ A.P j).card :=
      card_le_card inter_subset_right
    omega

end Access

variable {S : Type*} [Fintype S] [DecidableEq S] (A : Placement S)

/-- Recovery after the outage of one domain `d` and of `f` sites `F`: the three other domains
are reconstructed from the surviving sites. -/
def Recoverable (f : ℕ) : Prop :=
  ∀ d : Fin 4, ∀ F : Finset S, F.card ≤ f → ∀ i, i ≠ d → A.Reads (univ \ F) i

/-- Positive thresholds, privacy against one domain plus `c` sites, and recovery after one
domain plus `f` sites. -/
def Valid (c f : ℕ) : Prop := (∀ i, 0 < A.k i) ∧ A.Private c ∧ A.Recoverable f

/-- With four domains, recovery is a condition on every domain. -/
theorem recoverable_iff (f : ℕ) : A.Recoverable f ↔
    ∀ i, ∀ F : Finset S, F.card ≤ f → A.Reads (univ \ F) i := by
  refine ⟨fun h i F hF => ?_, fun h d F hF i _ => h i F hF⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 4, i ≠ d := by revert i; decide
  exact h d F hF i hd

/-- Domain `i` survives every `f` site outages exactly when `k i + f ≤ #(P i)`. -/
theorem survives_iff {f : ℕ} (i : Fin 4) (hk : 0 < A.k i) :
    (∀ F : Finset S, F.card ≤ f → A.Reads (univ \ F) i) ↔ A.k i + f ≤ (A.P i).card := by
  have e (F : Finset S) : (univ \ F) ∩ A.P i = A.P i \ F := by
    ext x; simp [and_comm]
  constructor
  · intro h
    -- take down `min f #(P i)` sites of domain `i`
    obtain ⟨F, hF, hFc⟩ :=
      exists_subset_card_eq (s := A.P i) (n := min f (A.P i).card) (min_le_right _ _)
    have hr := h F (by omega)
    rw [Reads, e, card_sdiff_of_subset hF, hFc] at hr
    omega
  · intro h F hF
    rw [Reads, e]
    have := le_card_sdiff F (A.P i)
    omega

/-- **The counting half of the model reduction**: a placement is valid exactly when its
thresholds are positive and its position counts satisfy availability and pairwise privacy in
min form. -/
theorem valid_iff {c f : ℕ} : A.Valid c f ↔
    (∀ i, 0 < A.k i) ∧ (∀ i, A.k i + f ≤ (A.P i).card) ∧
      ∀ i j, i ≠ j → c + 1 ≤ A.k i + A.k j - min (A.P i ∩ A.P j).card (min (A.k i) (A.k j)) := by
  rw [Valid, private_iff, recoverable_iff]
  constructor
  · rintro ⟨hk, hp, hr⟩
    have ha i : A.k i + f ≤ (A.P i).card := (A.survives_iff i (hk i)).1 (hr i)
    refine ⟨hk, ha, fun i j hij => (A.pair_iff i j ?_ ?_).1 (hp i j hij)⟩
    · have := ha i; omega
    · have := ha j; omega
  · rintro ⟨hk, ha, hp⟩
    refine ⟨hk, fun i j hij => (A.pair_iff i j ?_ ?_).2 (hp i j hij),
      fun i => (A.survives_iff i (hk i)).2 (ha i)⟩
    · have := ha i; omega
    · have := ha j; omega

/-- The type of a site: the domains with a position on it. -/
def type (x : S) : Finset (Fin 4) := univ.filter (fun i => x ∈ A.P i)

/-- The thresholds and the number of sites of each type. -/
def layout : Layout where
  k := A.k
  w T := (univ.filter (fun x => A.type x = T)).card

/-- Summing the site counts over the types with a property counts the sites of those types. -/
theorem layout_sum (p : Finset (Fin 4) → Prop) [DecidablePred p] :
    ∑ T ∈ univ.filter p, A.layout.w T = (univ.filter (fun x => p (A.type x))).card := by
  rw [card_eq_sum_card_fiberwise (f := A.type) (t := univ.filter p)
    (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_filter] at hT
  simp only [layout, filter_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨hT.2, rfl⟩
  · exact fun h => h.2

theorem layout_n (i : Fin 4) : A.layout.n i = (A.P i).card := by
  rw [Layout.n, layout_sum A (fun T => i ∈ T)]
  congr 1
  ext x
  simp [type]

theorem layout_s (i j : Fin 4) : A.layout.s i j = (A.P i ∩ A.P j).card := by
  rw [Layout.s, layout_sum A (fun T => i ∈ T ∧ j ∈ T)]
  congr 1
  ext x
  simp [type]

theorem layout_sites : A.layout.sites = Fintype.card S := by
  have h := layout_sum A (fun _ => True)
  simp only [filter_true] at h
  rw [Layout.sites, h, card_univ]

theorem layout_capsules : A.layout.capsules = A.capsules := by
  simp only [Layout.capsules, capsules, layout_n]

/-- A placement is valid exactly when its layout is admissible, with `C = c + 1`. -/
theorem layout_admissible {c f : ℕ} : A.layout.Admissible (c + 1) f ↔ A.Valid c f := by
  rw [valid_iff]
  simp only [Layout.Admissible, layout_n, layout_s]
  rfl

end Placement

namespace Layout

/-- `L.w T` sites of each type `T`, each holding one position of every domain in `T`. -/
def placement (L : Layout) : Placement (Σ T : Finset (Fin 4), Fin (L.w T)) where
  k := L.k
  P i := univ.filter (fun x => i ∈ x.1)

/-- Counting the sites of a layout's placement recovers the layout. -/
theorem placement_layout (L : Layout) : L.placement.layout = L := by
  have htype (x : Σ T : Finset (Fin 4), Fin (L.w T)) : L.placement.type x = x.1 := by
    ext i; simp [Placement.type, placement]
  obtain ⟨k, w⟩ := L
  simp only [Placement.layout, htype, Layout.mk.injEq]
  refine ⟨rfl, funext fun T => ?_⟩
  have e : univ.filter (fun x : Σ T : Finset (Fin 4), Fin (w T) => x.1 = T) =
      ({T} : Finset (Finset (Fin 4))).sigma (fun _ => univ) := by
    ext x; simp
  rw [e, card_sigma, sum_singleton, card_univ, Fintype.card_fin]

end Layout

end NestedThreshold
