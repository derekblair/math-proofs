import MathProofs.Erdos151.RamseyBranch
import Mathlib.Data.List.Sublists

/-! A spanning copy of the base determines a list of extra pairs in
the numbering of that copy. Count the two orientations separately. -/
open Finset
namespace Erdos151

def openings34 := (examples34.map Prod.fst).filterMap id

theorem openingFacts : openings34.Nodup ∧ ∀ e ∈ openings34,
    e.1 < e.2 ∧ bitGraph 34 base34 e.1 e.2 = false := by
  decide +kernel

def bothWays (F : List (Fin 34 × Fin 34)) := F ++ F.map Prod.swap

theorem in_bothWays {F : List (Fin 34 × Fin 34)} {x y : Fin 34} :
    (x,y) ∈ bothWays F ↔ (x,y) ∈ F ∨ (y,x) ∈ F := by
  simp [bothWays]

theorem count_bothWays {F : List (Fin 34 × Fin 34)} (f : F.Sublist openings34) :
    (bothWays F).toFinset.card = 2 * F.length := by
  have lt (x y) (h : (x,y) ∈ F) : x < y := (openingFacts.2 _ (f.subset h)).1
  have dis : Disjoint F.toFinset (F.toFinset.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h m
    obtain ⟨⟨u,v⟩,a,t⟩ := mem_image.mp m
    change (v,u) = (x,y) at t
    cases t
    exact (lt x y (List.mem_toFinset.mp h)).asymm (lt y x (List.mem_toFinset.mp a))
  have swap : (F.map Prod.swap).toFinset = F.toFinset.image Prod.swap := by
    ext z
    simp
  rw [bothWays,List.toFinset_append,swap,card_union_of_disjoint dis,
    card_image_of_injective _ (show Function.Injective (@Prod.swap (Fin 34) (Fin 34)) from
      Function.LeftInverse.injective (g := Prod.swap) (fun _ => rfl)),
    List.toFinset_card_of_nodup (openingFacts.1.sublist f),two_mul]

theorem mem_moreEdges {F : List (Fin 34 × Fin 34)} {x y : Fin 34} :
    moreEdges34 F x y = true ↔ bitGraph 34 base34 x y = true ∨ (x,y) ∈ bothWays F := by
  simp only [moreEdges34,Bool.or_eq_true,List.contains_iff_mem,in_bothWays,or_assoc]

theorem extra_pairs34 {X : Fin 34 → Finset (Fin 34)} {a b : ℕ} (r : ResidualGraph a b X)
    (inside : Contains34 X) :
    ∃ F, F.Sublist openings34 ∧ 258 + 2 * F.length = ∑ x, (X x).card ∧
      ∃ p, Represents X (moreEdges34 F) p := by
  obtain ⟨p,sub⟩ := inside
  let A := arcs (bitGraph 34 base34)
  let B := arcs (reindexed X p)
  let F := openings34.filter (fun e => decide (e ∈ B))
  have f : F.Sublist openings34 := List.filter_sublist
  obtain ⟨n,sym,_,all⟩ := facts34
  have symm {i j} (e : (i,j) ∈ B) : (j,i) ∈ B :=
    mem_arcs.mpr (decide_eq_true (r.edge _ _ (of_decide_eq_true (mem_arcs.mp e))).1)
  have flip {i j} (m : (i,j) ∈ B \ A) : (j,i) ∈ B \ A := by
    obtain ⟨e,no⟩ := mem_sdiff.mp m
    refine mem_sdiff.mpr ⟨symm e,?_⟩
    rw [mem_arcs,sym]
    exact fun t => no (mem_arcs.mpr t)
  have forward {i j} (m : (i,j) ∈ F) : (i,j) ∈ B \ A := by
    obtain ⟨u,t⟩ := List.mem_filter.mp m
    refine mem_sdiff.mpr ⟨of_decide_eq_true t,?_⟩
    rw [mem_arcs,(openingFacts.2 _ u).2]
    decide
  have backward {i j} (l : i < j) (m : (i,j) ∈ B \ A) : (i,j) ∈ F :=
    List.mem_filter.mpr ⟨List.mem_filterMap.mpr
      ⟨_,all i j l (edge_gap r sub m),rfl⟩,decide_eq_true (mem_sdiff.mp m).1⟩
  have eq : (bothWays F).toFinset = B \ A := by
    ext ⟨i,j⟩
    rw [List.mem_toFinset,in_bothWays]
    refine ⟨fun m => m.elim forward (fun e => flip (forward e)),fun m => ?_⟩
    rcases lt_trichotomy i j with l|rfl|l
    · exact .inl (backward l m)
    · exact (r.loopless _ (of_decide_eq_true (mem_arcs.mp (mem_sdiff.mp m).1))).elim
    · exact .inr (backward l (flip m))
  have ab : A ⊆ B := by
    rintro ⟨i,j⟩ t
    exact mem_arcs.mpr (decide_eq_true (sub i j (mem_arcs.mp t)))
  refine ⟨F,f,?_,p,?_⟩
  · rw [← count_bothWays f,eq,card_sdiff_of_subset ab,← count_arcs X p]
    have t := card_le_card ab
    change A.card = 258 at n
    change 258 + (B.card - A.card) = B.card
    omega
  · intro i j
    rw [mem_moreEdges,← List.mem_toFinset,eq,mem_sdiff]
    have iff : (i,j) ∈ B ↔ p j ∈ X (p i) := mem_arcs.trans ⟨of_decide_eq_true,decide_eq_true⟩
    rw [← iff]
    exact ⟨fun h => h.elim (fun u => ab (mem_arcs.mpr u)) And.left,fun h =>
      or_iff_not_imp_left.mpr fun t => ⟨h,fun m => t (mem_arcs.mp m)⟩⟩

end Erdos151
