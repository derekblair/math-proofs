import MathProofs.HasseJump.BagSelectTrace

/-! # Counting cut names and recording contact with a side

For any marked subset, remember only its size and its visible part.
A name marked in both regions must be visible on both boundaries.
This applies also to cut names whose witnessing edge may lie on
either side of the join.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset

variable {n : ℕ} {V W A B J K S X : Area n} {G H : Graph n}

abbrev Tally (n : ℕ) := ℕ × Area n

def tally (A J : Area n) : Tally n := (J.card,J ∩ A)

def addMarks (A : Area n) (l r : Tally n) : Tally n :=
  (l.1 + r.1 - (l.2 ∩ r.2).card,l.2 ∪ (r.2 ∩ A))

theorem addMarks_eq (left : V ∩ W ⊆ A) (right : V ∩ W ⊆ B)
    (j : J ⊆ V) (k : K ⊆ W) (av : A ⊆ V) :
    addMarks A (tally A J) (tally B K) = tally A (J ∪ K) := by
  have both : J ∩ A ∩ (K ∩ B) = J ∩ K := by
    ext x
    simp only [mem_inter]
    refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ?_⟩
    have m := mem_inter.mpr ⟨j h.1,k h.2⟩
    exact ⟨⟨h.1,left m⟩,h.2,right m⟩
  have vis : J ∩ A ∪ (K ∩ B ∩ A) = (J ∪ K) ∩ A := by
    ext x
    have lift : x ∈ K → x ∈ A → x ∈ B := fun m a => right (mem_inter.mpr ⟨av a,k m⟩)
    simp only [mem_inter,mem_union]
    tauto
  simp only [addMarks,tally,both,vis,card_union]

theorem addMarks_inter (left : V ∩ W ⊆ A) (right : V ∩ W ⊆ B) (av : A ⊆ V)
    (S : Area n) :
    addMarks A (tally A (S ∩ V)) (tally B (S ∩ W)) = tally A (S ∩ (V ∪ W)) := by
  rw [addMarks_eq left right inter_subset_right inter_subset_right av,
    ← inter_union_distrib_left]

def hits (G : Graph n) (S X : Area n) := S.filter fun s => ∃ x ∈ X, G x s = true

theorem hits_subset (g : Supported G V) : hits G S X ⊆ V := by
  intro s m
  obtain ⟨x,_,e⟩ := (mem_filter.mp m).2
  exact (g x s e).2

theorem hits_iff : (hits G S X).card = S.card ↔ Touch G X S := by
  constructor
  · intro e
    have eq : hits G S X = S := eq_of_subset_of_card_le (filter_subset _ _) e.ge
    exact fun s hs => (mem_filter.mp (show s ∈ hits G S X by rwa [eq])).2
  intro t
  exact congrArg Finset.card (show hits G S X = S from filter_true_of_mem t)

theorem hits_local (g : Supported G V) :
    hits G (S ∩ V) (X ∩ V) = hits G S X := by
  ext s
  simp only [hits,mem_filter,mem_inter]
  constructor
  · rintro ⟨⟨m,_⟩,x,⟨a,_⟩,e⟩
    exact ⟨m,x,a,e⟩
  rintro ⟨m,x,a,e⟩
  exact ⟨⟨m,(g x s e).2⟩,x,⟨a,(g x s e).1⟩,e⟩

theorem hits_join (g : Supported G V) (h : Supported H W)
    (av : A ⊆ V) (left : V ∩ W ⊆ A) (right : V ∩ W ⊆ B) :
    addMarks A (tally A (hits G S X)) (tally B (hits H S X)) =
      tally A (hits (edgeOr G H) S X) := by
  rw [addMarks_eq left right (hits_subset g) (hits_subset h) av]
  congr 1
  ext s
  simp only [hits,mem_union,mem_filter,edgeOr,Bool.or_eq_true,and_or_left,exists_or]

theorem edgeOr_supported (g : Supported G V) (h : Supported H W) :
    Supported (edgeOr G H) (V ∪ W) := by
  intro x y e
  rcases Bool.or_eq_true_iff.mp e with a | b
  · exact ⟨mem_union_left _ (g x y a).1,mem_union_left _ (g x y a).2⟩
  exact ⟨mem_union_right _ (h x y b).1,mem_union_right _ (h x y b).2⟩

end HasseJump.Frontier.Detour.Select.Colour
