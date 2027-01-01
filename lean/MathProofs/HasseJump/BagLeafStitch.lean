import MathProofs.HasseJump.BagLeafOracle
import MathProofs.HasseJump.BagLeafSize

/-! # Unfolding a directory query with one fork per exposed piece

The directory reader at (B,C) returns the child meeting C, without a
dummy root. Fold these children against a single tip B. Each child costs
strictly fewer forks than the number of names in its own component.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U B C F : Area n}
  {r : Row n → GuideTree n} {R : Rows n}

def Piece (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (v : Row n)
    (t : GuideTree n) :=
  Small k t ∧ Valid G U t ∧ allows G U v.1 (row t) = true ∧
    v.1 ∪ t.names = v.1 ∪ v.2 ∧ forks t < v.2.card

def stitch (r : Row n → GuideTree n) (B : Area n) : List (Area n) → GuideTree n
  | [] => .tip B
  | C :: L => .fork B (stitch r B L) (r (B,C))

def spanParts (L : List (Area n)) := L.toFinset.biUnion fun C => C

theorem stitch_spec (sym : ∀ x y, G x y = G y x) (sub : B ⊆ U) (cap : B.card ≤ k+1)
    {L : List (Area n)} (nd : L.Nodup)
    (ok : ∀ C ∈ L, C ∈ Guide.residual (induced G U) U B ∧ Piece G U k (B,C) (r (B,C))) :
    Branch G U k (B,B ∪ spanParts L) (stitch r B L) ∧
    forks (stitch r B L) ≤ (spanParts L).card := by
  induction L with
  | nil =>
    simp only [spanParts,List.toFinset_nil,biUnion_empty,union_empty,stitch]
    exact ⟨⟨small_tip.mpr cap,Valid.tip sub,rfl⟩,Nat.zero_le _⟩
  | cons W L ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨mc,sm,v,edge,cover,less⟩ := ok W List.mem_cons_self
    obtain ⟨⟨small,valid,e⟩,bound⟩ := ih rest (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    have apart : Disjoint W (spanParts L) := by
      refine disjoint_left.mpr fun x a b => ?_
      obtain ⟨D,m,d⟩ := mem_biUnion.mp b
      have md := List.mem_toFinset.mp m
      have off : x ∉ B := by
        obtain ⟨z,_,eq⟩ := residual_mem mc
        rw [eq] at a
        exact (mem_sdiff.mp (sideOf_subset _ _ _ a)).2
      have same := sideOf_eq_of_mem (induced_sym sym) off (residual_comp mc)
        (residual_comp (ok D (List.mem_cons_of_mem _ md)).1) a d
      exact fresh (same.symm ▸ md)
    have step : spanParts (W :: L) = W ∪ spanParts L := by
      rw [spanParts,List.toFinset_cons,biUnion_insert]
      rfl
    have bag : B = (stitch r B L).bag := (Prod.mk.inj e).1
    have names : (stitch r B L).names = B ∪ spanParts L := (Prod.mk.inj e).2.symm
    change B ∪ (r (B,W)).names = B ∪ W at cover
    have meet : (stitch r B L).names ∩ (r (B,W)).names ⊆ B := by
      intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      rw [names] at a
      have hit : x ∈ B ∪ W := cover ▸ mem_union_right B b
      by_cases xb : x ∈ B
      · exact xb
      exact (disjoint_left.mp apart ((mem_union.mp hit).resolve_left xb)
        ((mem_union.mp a).resolve_left xb)).elim
    have left : allows G U B (row (stitch r B L)) = true := by
      simpa only [← bag] using (child_valid valid.1 valid.2.1 inter_subset_left valid.2.2).2
    rw [stitch,step]
    refine ⟨⟨small_fork.mpr ⟨cap,small,sm⟩,
      (valid_fork sym).mpr ⟨sub,valid,v,left,edge,meet⟩,Prod.ext rfl ?_⟩,?_⟩
    · change B ∪ (W ∪ spanParts L) = B ∪ ((stitch r B L).names ∪ (r (B,W)).names)
      rw [names]
      ext x
      have eq := Finset.ext_iff.mp cover x
      simp only [mem_union] at eq ⊢
      tauto
    rw [forks,card_union_of_disjoint apart]
    change forks (r (B,W)) < W.card at less
    omega

end HasseJump.Frontier.Detour.Leaf.Direction
