import MathProofs.HasseTreedepth.Gadget

/-!
# Height

`heightLE_gadget`: every chain of the gadget poset has at most `3 r + 9` elements. The rank
function `rank` is strictly monotone (`rank_lt_of_prec`) with values at most `3 r + 8`. This is
two below the PR's `3 r + 11`: a chain uses at most one element from each of the `3 r + 9`
rank levels.
-/

universe u v

namespace HasseTreedepth

open Elem

/-- Height at most `h`: every chain (a set of pairwise comparable elements) has at most `h`
elements. -/
def HeightLE {X : Type*} (lt : X → X → Prop) (h : ℕ) : Prop :=
  ∀ S : Finset X, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → lt a b ∨ lt b a) → S.card ≤ h

/-- A strictly monotone rank with values at most `B` bounds the height by `B + 1`. -/
theorem heightLE_of_rank {X : Type*} {lt : X → X → Prop} (ρ : X → ℕ) (B : ℕ)
    (hρ : ∀ a b, lt a b → ρ a < ρ b) (hB : ∀ a, ρ a ≤ B) : HeightLE lt (B + 1) := by
  intro S hS
  classical
  have hinj : Set.InjOn ρ S := by
    intro a ha b hb hab
    by_contra hne
    rcases hS a ha b hb hne with h | h
    · exact (hρ _ _ h).ne hab
    · exact (hρ _ _ h).ne hab.symm
  calc S.card = (S.image ρ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (B + 1)).card := Finset.card_le_card fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (hB a))
    _ = B + 1 := Finset.card_range _

variable {V : Type u} {E : Type v} {r p s : ℕ} {left right : E → V}

/-- A rank: three levels per anchor gap, anchors on every third level. -/
def rank : Elem V E r p s → ℕ
  | anchor i => if (i : ℕ) = r + 3 then 3 * r + 8 else 3 * i
  | stick j _ => 3 * j + 1
  | colorLeaf i _ => 3 * i + 1
  | colorTop i => 3 * i + 2
  | vertexLeaf _ _ => 3 * r + 1
  | vertexTop _ => 3 * r + 2
  | edgeLeaf _ _ => 3 * r + 4
  | edgeTop _ => 3 * r + 5
  | lower _ i => 3 * i + 3
  | upper _ _ => 3 * r + 3
  | pair _ _ _ => 3 * r + 7

theorem rank_le (x : Elem V E r p s) : rank x ≤ 3 * r + 8 := by
  cases x <;> simp only [rank] <;> (try split_ifs) <;> omega

theorem rank_lt_of_le {x y : Elem V E r p s} (h : up x ≤ down y) : rank x < rank y := by
  cases x <;> cases y <;> simp only [up, down, rank] at h ⊢ <;> (try split_ifs at h ⊢) <;> omega

theorem rank_lt_of_loc {x y : Elem V E r p s} (h : Loc left right x y) : rank x < rank y := by
  cases x <;> cases y <;> simp only [Loc] at h <;> simp only [rank] <;> (try subst_vars) <;>
    omega

theorem rank_lt_of_prec {x y : Elem V E r p s} (h : prec left right x y) : rank x < rank y := by
  rcases prec_iff.1 h with h | h
  · exact rank_lt_of_le h
  · exact rank_lt_of_loc h

/-- **Height.** Every chain of the gadget poset has at most `3 r + 9` elements. -/
theorem heightLE_gadget : HeightLE (prec left right : Elem V E r p s → Elem V E r p s → Prop)
    (3 * r + 9) :=
  heightLE_of_rank rank (3 * r + 8) (fun _ _ => rank_lt_of_prec) rank_le

end HasseTreedepth
