import MathProofs.HasseJump.BagPatchCensus

/-! # Keeping only separators inside a selected family of bags

The predicate is on sets in the original graph. In particular a prefix
may inherit a set that would fail a connectivity test on that prefix.
The output rows need no membership test, even for the two-cut rule.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Patch

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {F : Source n}
  {vs : List (Fin n)} {B X : Area n} {P : Area n → Prop}

def Hereditary (P : Area n → Prop) := ∀ ⦃A B⦄, A ⊆ B → P B → P A

def Supplies (G : Fin n → Fin n → Bool) (k : ℕ) (F : Source n)
    (P : Area n → Prop) (U : Area n) :=
  ∀ S, Minimal G U S → S.card ≤ k → P S → S ∈ F U

theorem selected_rows (sym : ∀ x y, G x y = G y x) (down : Hereditary P)
    (ok : Along (Supplies G k F P) vs) (nd : vs.Nodup)
    (c : Candidate G vs.toFinset B) (sz : B.card ≤ k+1) (keep : P B) :
    B ∈ rows G k F vs := by
  induction vs generalizing B with
  | nil =>
    have sub : B ⊆ ∅ := by simpa only [List.toFinset_nil] using c.sub
    rw [rows,mem_singleton]
    exact Subset.antisymm sub (empty_subset _)
  | cons v vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at c
    rw [rows,Patch.extend]
    refine mem_filter.mpr ⟨?_,sz⟩
    by_cases mv : v ∈ B
    · have small : (B.erase v).card ≤ k := by have := card_erase_add_one mv; omega
      have pass : P (B.erase v) := down (erase_subset _ _) keep
      rcases c.inside (fun m => fresh (List.mem_toFinset.mp m)) mv with ⟨prev,eq⟩ | m
      · have old := ih ok.2 tail prev (small.trans (Nat.le_succ _)) pass
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,old,eq⟩))
      exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨B.erase v,ok.1 _ m small pass,insert_erase mv⟩))
    rcases c.outside sym mv with ⟨prev,eq⟩ | ⟨S,ss,T,tt,s,t,eq⟩
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨B,ih ok.2 tail prev sz keep,eq⟩))
    have ls := card_lt_card ss
    have lt := card_lt_card tt
    exact mem_union_right _ (mem_biUnion.mpr ⟨S,ok.1 S s (by omega) (down ss.1 keep),
      mem_image.mpr ⟨T,Along.here ok.2 T t (by omega) (down tt.1 keep),eq⟩⟩)

theorem selected_bank (sym : ∀ x y, G x y = G y x) (down : Hereditary P)
    (ok : Along (Supplies G k F P) vs) (nd : vs.Nodup) (all : vs.toFinset = univ)
    (c : Candidate G univ B) (sz : B.card ≤ k+1) (keep : P B) (sub : X ⊆ B) :
    X ∈ bank G k F vs := by
  have hit := selected_rows sym down ok nd (B := B) (by rw [all]; exact c) sz keep
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨B,hit,mem_powerset.mpr sub⟩)

end HasseJump.Frontier.Detour.Select
