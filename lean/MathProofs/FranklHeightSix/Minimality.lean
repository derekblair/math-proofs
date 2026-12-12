import MathProofs.FranklHeightSix.Deletion
import MathProofs.FranklHeightSix.Small
import Mathlib.Data.Finset.Max

/-!
# Consequences of minimality (Tian, arXiv:2608.25147v1, Section 2)

For a minimum counterexample `F` of height at most `h`:
* every nonempty union-closed subfamily with fewer members has a strict-majority element
  (`IsMinimum.exists_majority`);
* `|F|` is even and some coordinate is *critical*, lying in exactly half of the members
  (Tian, Lemma 2.2);
* `F` is separating: distinct coordinates of the universe have distinct occurrence sets
  (Tian, Lemma 2.1).

`avoidTop F a` is Tian's `C_a`, the union of the members avoiding `a`. A coordinate `w` is
*undominated* when `w ∈ C_b` for every other coordinate `b`; in a separating family an element
of largest frequency within any set of coordinates closed under domination is undominated.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- Distinct coordinates of the universe have distinct occurrence sets. -/
def Separating (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ ground F, ∀ y ∈ ground F, x ≠ y → ∃ A ∈ F, ¬(x ∈ A ↔ y ∈ A)

/-- Tian's `C_a`: the union of the members avoiding `a`. -/
def avoidTop (F : Finset (Finset α)) (a : α) : Finset α := ground (F.filter (a ∉ ·))

theorem mem_avoidTop {a z : α} : z ∈ avoidTop F a ↔ ∃ A ∈ F, a ∉ A ∧ z ∈ A := by
  simp [avoidTop, mem_ground, and_assoc]

theorem not_mem_avoidTop (a : α) : a ∉ avoidTop F a := by
  rw [mem_avoidTop]; rintro ⟨A, _, ha, ha'⟩; exact ha ha'

theorem subset_avoidTop {a : α} {A : Finset α} (hA : A ∈ F) (ha : a ∉ A) : A ⊆ avoidTop F a :=
  fun _ hz => mem_avoidTop.2 ⟨A, hA, ha, hz⟩

theorem avoidTop_subset_ground (a : α) : avoidTop F a ⊆ ground F := by
  intro z hz
  obtain ⟨A, hA, _, hz⟩ := mem_avoidTop.1 hz
  exact subset_ground hA hz

theorem avoidTop_mem (hcl : UnionClosed F) {a : α} (hex : ∃ A ∈ F, a ∉ A) : avoidTop F a ∈ F := by
  obtain ⟨A, hA, ha⟩ := hex
  exact hcl.biUnion_mem (filter_subset _ _) ⟨A, mem_filter.2 ⟨hA, ha⟩⟩

/-- `z ∉ C_a` exactly when every member containing `z` contains `a`. -/
theorem not_mem_avoidTop_iff {a z : α} : z ∉ avoidTop F a ↔ ∀ A ∈ F, z ∈ A → a ∈ A := by
  rw [mem_avoidTop]; push Not; exact forall₂_congr fun A _ => by tauto

/-- `w` is undominated: it lies in `C_b` for every other coordinate `b` of the universe. -/
def Undominated (F : Finset (Finset α)) (w : α) : Prop :=
  ∀ b ∈ ground F, b ≠ w → w ∈ avoidTop F b

/-- If every member containing `w` contains `b`, then `b` is at least as frequent as `w`,
and strictly more frequent when some member separates them. -/
theorem freq_le_of_dom {w b : α} (hdom : ∀ A ∈ F, w ∈ A → b ∈ A) : freq F w ≤ freq F b :=
  card_le_card fun A hA => by
    rw [mem_filter] at hA ⊢; exact ⟨hA.1, hdom A hA.1 hA.2⟩

theorem freq_lt_of_dom {w b : α} (hdom : ∀ A ∈ F, w ∈ A → b ∈ A)
    (hsep : ∃ A ∈ F, ¬(w ∈ A ↔ b ∈ A)) : freq F w < freq F b := by
  obtain ⟨A, hA, hAwb⟩ := hsep
  have hb : b ∈ A ∧ w ∉ A := by
    by_cases hw : w ∈ A
    · exact absurd (iff_of_true hw (hdom A hA hw)) hAwb
    · exact ⟨by by_contra hb; exact hAwb (iff_of_false hw hb), hw⟩
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun B hB => ?_, fun e => ?_⟩
  · rw [mem_filter] at hB ⊢; exact ⟨hB.1, hdom B hB.1 hB.2⟩
  · have : A ∈ F.filter (w ∈ ·) := e ▸ mem_filter.2 ⟨hA, hb.1⟩
    exact hb.2 (mem_filter.1 this).2

/-- In a separating family, a coordinate of largest frequency inside a set `D` of coordinates
that is closed under domination is undominated. -/
theorem undominated_of_max (hsep : Separating F) {D : Finset α} (hD : D ⊆ ground F)
    (hup : ∀ w ∈ D, ∀ b ∈ ground F, (∀ A ∈ F, w ∈ A → b ∈ A) → b ∈ D)
    {w : α} (hw : w ∈ D) (hmax : ∀ b ∈ D, freq F b ≤ freq F w) : Undominated F w := by
  intro b hb hbw
  by_contra hwb
  have hdom := not_mem_avoidTop_iff.1 hwb
  have hlt := freq_lt_of_dom hdom (hsep w (hD hw) b hb hbw.symm)
  exact absurd (hmax b (hup w hw b hb hdom)) (not_le.2 hlt)

section Minimum

variable (hF : IsMinimum h F)
include hF

/-- A nonempty union-closed subfamily with fewer members has a strict-majority element. -/
theorem IsMinimum.exists_majority {G : Finset (Finset α)} (hGF : G ⊆ F) (hne : G.Nonempty)
    (hcl : UnionClosed G) (hlt : G.card < F.card) : ∃ x, G.card < 2 * freq G x := by
  by_contra hno
  push Not at hno
  have hG : Counterexample h G :=
    ⟨hne, fun A hA => hF.counterexample.members A (hGF hA), hcl,
      hF.counterexample.height.mono hGF, hno⟩
  exact absurd (hF.card_le G hG) (not_le.2 hlt)

/-- Deleting a member of smallest size leaves a union-closed family. -/
theorem unionClosed_erase_min {A₀ : Finset α} (hmin : ∀ A ∈ F, A₀.card ≤ A.card) :
    UnionClosed (F.erase A₀) := by
  intro A hA B hB
  rw [mem_erase] at hA hB ⊢
  refine ⟨fun e => hA.1 ?_, hF.counterexample.closed _ hA.2 _ hB.2⟩
  exact eq_of_subset_of_card_le (e ▸ subset_union_left) (hmin A hA.2)

theorem IsMinimum.two_le_card : 2 ≤ F.card := by
  obtain ⟨A, hA⟩ := hF.counterexample.nonempty
  obtain ⟨x, hx⟩ := hF.counterexample.members A hA
  have hpos : 1 ≤ freq F x := card_pos.2 ⟨A, mem_filter.2 ⟨hA, hx⟩⟩
  have := hF.counterexample.noMajority x
  omega

/-- Tian, Lemma 2.2: the number of members is even. -/
theorem IsMinimum.even_card : 2 * (F.card / 2) = F.card := by
  obtain ⟨A₀, hA₀, hmin⟩ := exists_min_image F card hF.counterexample.nonempty
  by_contra hodd
  have hodd' : F.card % 2 = 1 := by omega
  have hcl := unionClosed_erase_min hF hmin
  have hcard : (F.erase A₀).card = F.card - 1 := card_erase_of_mem hA₀
  have h2 := hF.two_le_card
  have hne : (F.erase A₀).Nonempty := by
    rw [← card_pos, hcard]; omega
  have hG : Counterexample h (F.erase A₀) := by
    refine ⟨hne, fun A hA => hF.counterexample.members A (mem_of_mem_erase hA), hcl,
      hF.counterexample.height.mono (erase_subset _ _), fun x => ?_⟩
    have h1 := freq_mono (erase_subset A₀ F) x
    have h2 := hF.counterexample.noMajority x
    rw [hcard]; omega
  have := hF.card_le _ hG
  omega

/-- Tian, Lemma 2.2: some coordinate is critical, lying in exactly half of the members. -/
theorem IsMinimum.exists_critical : ∃ x, 2 * freq F x = F.card := by
  obtain ⟨A₀, hA₀, hmin⟩ := exists_min_image F card hF.counterexample.nonempty
  have hcl := unionClosed_erase_min hF hmin
  have hcard : (F.erase A₀).card = F.card - 1 := card_erase_of_mem hA₀
  have h2 := hF.two_le_card
  have heven := hF.even_card
  have hne : (F.erase A₀).Nonempty := by rw [← card_pos, hcard]; omega
  obtain ⟨x, hx⟩ := hF.exists_majority (erase_subset _ _) hne hcl (by rw [hcard]; omega)
  refine ⟨x, ?_⟩
  have h1 := freq_mono (erase_subset A₀ F) x
  have h3 := hF.counterexample.noMajority x
  rw [hcard] at hx
  omega

/-- Every coordinate is avoided by some member. -/
theorem IsMinimum.exists_avoid (a : α) : ∃ A ∈ F, a ∉ A := by
  by_contra hall
  push Not at hall
  have hfull : freq F a = F.card := by
    unfold freq; rw [filter_true_of_mem hall]
  have := hF.counterexample.noMajority a
  have := hF.two_le_card
  omega

theorem IsMinimum.avoidTop_mem (a : α) : avoidTop F a ∈ F :=
  FranklHeightSix.avoidTop_mem hF.counterexample.closed (hF.exists_avoid a)

/-- Tian, Lemma 2.1: a minimum counterexample is separating. -/
theorem IsMinimum.separating : Separating F := by
  intro x hx y hy hxy
  by_contra hno
  push Not at hno
  -- deleting `y` is injective, because `x` and `y` occur together
  have hinj : Set.InjOn (·.erase y) (F : Set (Finset α)) := by
    intro A hA B hB hAB
    simp only at hAB
    ext z
    by_cases hz : z = y
    · subst hz
      rw [← hno A hA, ← hno B hB]
      have := congrArg (x ∈ ·) hAB
      simpa [mem_erase, hxy] using this
    · have := congrArg (z ∈ ·) hAB
      simpa [mem_erase, hz] using this
  have hsing : ({y} : Finset α) ∉ F := by
    intro hy1
    have := (hno _ hy1).2 (mem_singleton_self y)
    exact hxy (mem_singleton.1 this)
  have hG := hF.counterexample.image_erase hinj hsing
  have hcard : (F.image (·.erase y)).card = F.card := card_image_of_injOn hinj
  have hle := hF.ground_le _ hG hcard
  rw [ground_image_erase, card_erase_of_mem hy] at hle
  have := card_pos.2 ⟨y, hy⟩
  omega

/-- A critical coordinate is undominated (Tian, Lemma 2.3 (iii)). -/
theorem IsMinimum.undominated_of_critical {x : α} (hx : 2 * freq F x = F.card)
    (hxg : x ∈ ground F) : Undominated F x := by
  refine undominated_of_max hF.separating subset_rfl (fun _ _ b hb _ => hb) hxg fun b _ => ?_
  have := hF.counterexample.noMajority b
  omega

/-- For a coordinate `z` of the universe, some undominated coordinate occurs in every member
containing `z` (it may be `z` itself). -/
theorem IsMinimum.exists_undominated_dom {z : α} (hz : z ∈ ground F) :
    ∃ w ∈ ground F, Undominated F w ∧ ∀ A ∈ F, z ∈ A → w ∈ A := by
  let D := (ground F).filter (fun w => ∀ A ∈ F, z ∈ A → w ∈ A)
  have hzD : z ∈ D := mem_filter.2 ⟨hz, fun _ _ h => h⟩
  obtain ⟨w, hwD, hmax⟩ := exists_max_image D (freq F) ⟨z, hzD⟩
  have hw := mem_filter.1 hwD
  refine ⟨w, hw.1, undominated_of_max hF.separating (filter_subset _ _) ?_ hwD hmax, hw.2⟩
  intro u hu b hb hdom
  exact mem_filter.2 ⟨hb, fun A hA hzA => hdom A hA ((mem_filter.1 hu).2 A hA hzA)⟩

/-- Distinct coordinates of the universe have distinct sets `C_a` (Tian, Lemma 2.3 (ii)). -/
theorem IsMinimum.avoidTop_injOn : Set.InjOn (avoidTop F) (ground F : Set α) := by
  intro a ha b hb hab
  by_contra hne
  obtain ⟨A, hA, hAab⟩ := hF.separating a ha b hb hne
  by_cases haA : a ∈ A
  · have hbA : b ∉ A := fun hbA => hAab (iff_of_true haA hbA)
    have : a ∈ avoidTop F b := subset_avoidTop hA hbA haA
    rw [← hab] at this
    exact not_mem_avoidTop a this
  · have hbA : b ∈ A := by by_contra hbA; exact hAab (iff_of_false haA hbA)
    have : b ∈ avoidTop F a := subset_avoidTop hA haA hbA
    rw [hab] at this
    exact not_mem_avoidTop b this

end Minimum

theorem avoidTop_ne_ground {a : α} (ha : a ∈ ground F) : avoidTop F a ≠ ground F :=
  fun e => not_mem_avoidTop (F := F) a (e ▸ ha)

end FranklHeightSix
