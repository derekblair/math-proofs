import MathProofs.HasseJump.BagCompletionStep

/-! # A deterministic tree after the last decision

There are no oracle calls below the root. Each fork consumes one
interior vertex and sends the other vertices to disjoint children.
-/

namespace HasseJump.Frontier.Exact.Completion
open HasseTreedepth Param Finset BagTree
open Atoms.Incident (Border)
open Slices (part tag)
open scoped Classical
noncomputable section

variable (P : Poset) (H : Fin P.code.N → Fin P.code.N → Prop)

def tree : ℕ → Finset (Fin P.code.N) → Finset (Fin P.code.N) → BagTree (Fin P.code.N)
  | 0, _, B => .tip (row B)
  | j+1, S, B =>
    if ne : S.Nonempty then
      let D := part P B (tag P B (S.min' ne))
      let Z := choices P H D B
      if ok : Z.Nonempty then
        let z := Z.min' ok
        .fork (row B) (tree j (D.erase z) (insert z (contacts P D B))) (tree j (S \ D) B)
      else .tip (row B)
    else .tip (row B)

variable {P H} {S B : Finset (Fin P.code.N)} {k : ℕ}

private theorem glue {D C : Finset (Fin P.code.N)} {z : Fin P.code.N}
    {l r : BagTree (Fin P.code.N)} (small : B.card ≤ k+1)
    (sep : Disjoint S B) (sub : D ⊆ S) (mz : z ∈ D) (zc : z ∈ C)
    (cap : C ⊆ insert z B) (cross : Border P D C)
    (left : Witness P k (D.erase z) C l) (right : Witness P k (S \ D) B r) :
    Witness P k S B (.fork (row B) l r) := by
  obtain ⟨count,cover,meet,atLeft,edges⟩ := Slices.parts (G := HasseAdj P.code.rel)
    sep sub mz zc cap (fun x hx y hy e => cross x hx y hy (e.elim id Or.symm))
  refine ⟨?_,rfl,?_,?_⟩
  · refine CoversRegion.fork (X := B) (L := D.erase z ∪ C) (R := (S \ D) ∪ B)
      (row_nd B) (row_set B) subset_union_right cover meet edges left.full ?_ right.full ?_
    · intro x hx
      rw [left.root,← List.mem_toFinset,row_set]
      exact atLeft x hx
    · intro x hx
      rw [right.root,← List.mem_toFinset,row_set]
      exact (mem_inter.mp hx).2
  · rintro (_ | ⟨a,p⟩)
    · exact (row_length B).le.trans small
    cases a
    · exact left.small p
    · exact right.small p
  · rw [write,List.length_append,List.length_append,List.length_singleton,left.length,right.length]
    omega

theorem tree_spec [DecidableRel H] {r : Fin P.code.N → Fin P.code.N → Bool}
    (h : Frontier.Valid H r k) (closed : Sealed H k) (inc : Inside (HasseAdj P.code.rel) H)
    (fuel : ℕ) (cl : CliqueOn H B) (sep : Disjoint S B) (fence : Border P S B)
    (room : S.card < fuel) : Witness P k S B (tree P H fuel S B) := by
  induction fuel generalizing S B with
  | zero => omega
  | succ j ih =>
    have small := clique_size h cl
    by_cases ne : S.Nonempty
    · let i := tag P B (S.min' ne)
      let D := part P B i
      have info := component sep fence (S.min'_mem ne)
      have sub : D ⊆ S := info.2.1
      have ok : (choices P H D B).Nonempty := available h closed inc cl info.1
      let z := (choices P H D B).min' ok
      obtain ⟨mz,zc,cap,next,dis,left,cross⟩ :=
        step sep sub info.2.2.1 ((choices P H D B).min'_mem ok)
      have count : S.card = (D.erase z).card + (S \ D).card + 1 :=
        (Slices.parts (G := HasseAdj P.code.rel) sep sub mz zc cap
          (fun x hx y hy e => cross x hx y hy (e.elim id Or.symm))).1
      have hl := ih (S := D.erase z) (B := insert z (contacts P D B)) next dis left (by omega)
      have hr := ih (S := S \ D) (B := B) cl (sep.mono_left (show S \ D ⊆ S from sdiff_subset)) info.2.2.2 (by omega)
      have pick : (choices P H (part P B (tag P B (S.min' ne))) B).Nonempty := ok
      simp only [tree,dif_pos ne,dif_pos pick]
      exact glue small sep sub mz zc cap cross hl hr
    · rw [tree,dif_neg ne]
      have empty := not_nonempty_iff_eq_empty.mp ne
      subst S
      refine ⟨?_,rfl,?_,?_⟩
      · rw [empty_union]
        exact CoversRegion.tip (row_nd B) (row_set B)
      · rintro (_ | ⟨a,p⟩)
        · exact (row_length B).le.trans small
        · exact Nat.zero_le _
      · simp [write]

theorem extract (inc : Inside (HasseAdj P.code.rel) H)
    (width : TreewidthLE H k) (closed : Sealed H k) :
    let T := tree P H (P.code.N+1) univ ∅
    BagTree.Valid (HasseAdj P.code.rel) T k ∧ (write Fin.val T).length = 2*P.code.N+1 := by
  obtain ⟨D⟩ := width
  obtain ⟨r,h⟩ := Frontier.complete H k D
  have cert := tree_spec (P := P) (S := univ) (B := ∅) h closed inc (P.code.N+1)
    (by simp [CliqueOn]) (by simp) (by simp [Border]) (by simp)
  exact ⟨⟨by simpa using cert.full,cert.small⟩,by simpa using cert.length⟩

end
end HasseJump.Frontier.Exact.Completion
