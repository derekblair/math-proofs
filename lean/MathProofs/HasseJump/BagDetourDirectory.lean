import MathProofs.HasseJump.BagDetourPrefix
import MathProofs.HasseJump.BagDetourWide

/-! # One successor per old row and additive growth

Extra rows do not need a test for being potential maximal cliques.
Only a size filter is used. Vertex lists are read from right to left.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ}

def grow (G : Fin n → Fin n → Bool) (k h : ℕ) (U : Area n) (v : Fin n)
    (old : Finset (Area n)) : Finset (Area n) :=
  let D := cuts G (insert v U) k h
  let E := cuts G U k h
  (old.image (heir G U v) ∪ D.image (insert v) ∪
    D.biUnion (fun s => E.image (fun t => s ∪ t))).filter (fun B => B.card ≤ k+1)

def build (G : Fin n → Fin n → Bool) (k h : ℕ) : List (Fin n) → Finset (Area n)
  | [] => {∅}
  | v :: vs => grow G k h vs.toFinset v (build G k h vs)

def quota (n k h : ℕ) := n^2 * (max 1 (2*h-1))^k

theorem grow_card (G : Fin n → Fin n → Bool) (k h : ℕ) (U : Area n) (v : Fin n)
    (old : Finset (Area n)) :
    (grow G k h U v old).card ≤ old.card + quota n k h + quota n k h * quota n k h := by
  have d : (cuts G (insert v U) k h).card ≤ quota n k h := card_cuts _ _ _ _
  have e : (cuts G U k h).card ≤ quota n k h := card_cuts _ _ _ _
  unfold grow
  refine (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (card_image_le.trans d))) ?_))
  exact (card_biUnion_le_card_mul _ _ (quota n k h) (fun _ _ => card_image_le.trans e)).trans
    (Nat.mul_le_mul_right _ d)

theorem build_card (G : Fin n → Fin n → Bool) (k h : ℕ) (vs : List (Fin n)) :
    (build G k h vs).card ≤ 1 + vs.length * (quota n k h + quota n k h * quota n k h) := by
  induction vs with
  | nil => simp [build]
  | cons v vs ih =>
    rw [build,List.length_cons,Nat.succ_mul]
    exact (grow_card _ _ _ _ _ _).trans (by omega)

variable {G : Fin n → Fin n → Bool} {k h : ℕ} {B : Area n}

theorem build_small {vs : List (Fin n)} (m : B ∈ build G k h vs) : B.card ≤ k+1 := by
  cases vs with
  | nil =>
    rw [build,mem_singleton] at m
    simp [m]
  | cons v vs =>
    rw [build,grow] at m
    exact (mem_filter.mp m).2

def Geometry (G : Fin n → Fin n → Bool) (k h : ℕ) :=
  ∀ U S, Minimal G U S → S.card ≤ k → FullSides G U S h

theorem build_mem (sym : ∀ x y, G x y = G y x) (ready : Geometry G k h ∨ n ≤ 2*h-1)
    {vs : List (Fin n)} (nd : vs.Nodup) (c : Candidate G vs.toFinset B)
    (sz : B.card ≤ k+1) : B ∈ build G k h vs := by
  have cut (U S) (m : Minimal G U S) (small : S.card ≤ k) : S ∈ cuts G U k h := by
    rcases ready with geo | wide
    · exact mem_cuts sym m small (geo _ _ m small)
    exact mem_cuts_wide sym m small wide
  induction vs generalizing B with
  | nil =>
    have sub : B ⊆ ∅ := by simpa only [List.toFinset_nil] using c.sub
    rw [build,mem_singleton]
    exact Subset.antisymm sub (empty_subset _)
  | cons v vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at c
    rw [build,grow]
    refine mem_filter.mpr ⟨?_,sz⟩
    by_cases mv : v ∈ B
    · have small : (B.erase v).card ≤ k := by have := card_erase_add_one mv; omega
      rcases c.inside (fun m => fresh (List.mem_toFinset.mp m)) mv with ⟨prev,eq⟩ | m
      · exact mem_union_left _ (mem_union_left _
          (mem_image.mpr ⟨B.erase v,ih (B := B.erase v) tail prev (small.trans (Nat.le_succ _)),eq⟩))
      exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨B.erase v,cut _ _ m small,insert_erase mv⟩))
    rcases c.outside sym mv with ⟨prev,eq⟩ | ⟨S,ss,T,tt,s,t,eq⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨B,ih (B := B) tail prev sz,eq⟩))
    have ls := card_lt_card ss
    have lt := card_lt_card tt
    exact mem_union_right _ (mem_biUnion.mpr ⟨S,cut _ _ s (by omega),
      mem_image.mpr ⟨T,cut _ _ t (by omega),eq⟩⟩)

def boundaries (G : Fin n → Fin n → Bool) (k h : ℕ) :=
  insert (∅ : Area n) ((build G k h (List.finRange n)).biUnion Finset.powerset)

theorem boundaries_card (G : Fin n → Fin n → Bool) (k h : ℕ) :
    (boundaries G k h).card ≤
      (1 + n * (quota n k h + quota n k h * quota n k h)) * 2^(k+1) + 1 := by
  have rows := build_card G k h (List.finRange n)
  rw [List.length_finRange] at rows
  unfold boundaries
  refine (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_biUnion_le_card_mul _ _ (2^(k+1)) ?_).trans (Nat.mul_le_mul_right _ rows)))
  intro X m
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (build_small m)

theorem boundaries_mem (sym : ∀ x y, G x y = G y x)
    (ready : Geometry G k h ∨ n ≤ 2*h-1) (c : Candidate G univ B)
    (sz : B.card ≤ k+1) {X} (sub : X ⊆ B) : X ∈ boundaries G k h := by
  have full : (List.finRange n).toFinset = univ := by ext; simp
  have m := build_mem sym ready (List.nodup_finRange n) (B := B) (by rw [full]; exact c) sz
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨B,m,mem_powerset.mpr sub⟩)

end HasseJump.Frontier.Detour
