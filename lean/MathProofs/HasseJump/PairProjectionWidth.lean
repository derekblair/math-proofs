import MathProofs.HasseJump.PairProjectionList
import MathProofs.HasseJump.WidthContraction
import MathProofs.HasseJump.PairFeedback

/-! # Width and feedback bounds without a supplied deletion

Delete the surplus cross edges before contracting private edges.
This comparison works for every accepted order at height at most two.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Param Finset PairGraph

theorem width {P : Poset} (h : P.code.height ≤ 2) (pairs : KnownPairs P.code) :
    let H := HasseAdj (code P.code).rel
    let G := HasseAdj P.code.rel
    treewidth H ≤ treewidth G ∧ feedbackNumber H ≤ feedbackNumber G := by
  classical
  obtain ⟨hn,pr,strict⟩ := (recognize h).mp pairs
  let e := label hn
  let r := (code P.code).rel
  have : IsStrictOrder _ r := strict
  let G := HasseAdj P.code.rel
  have sub : ∀ x y, lifted r x y → G (e x) (e y) := copy_edges h pr
  constructor
  · have before := treewidthLE_comap (H := lifted r) e sub (treewidth_attained G)
    refine Nat.sInf_le (s := {t | TreewidthLE (HasseAdj r) t})
      (Frontier.contract_stars Prod.fst (fun x => (x,false)) (fun _ => rfl) ?_ ?_ before)
    · rintro ⟨x,b⟩
      cases b
      · exact .inl rfl
      · exact .inr (.inl (copies_adj.mpr (.inr ⟨rfl,rfl,.inl rfl⟩)))
    · rintro x y (xy | yx)
      · exact ⟨(x,false),(y,true),rfl,rfl,copies_adj.mpr (.inl ⟨rfl,rfl,.inr xy⟩)⟩
      · exact ⟨(x,true),(y,false),rfl,rfl,copies_adj.mpr (.inr ⟨rfl,rfl,.inr yx⟩)⟩
  · obtain ⟨A,forest,num⟩ := feedback_attained G
    let B := A.map e.symm.toEmbedding
    have mem (x) : x ∈ B ↔ e x ∈ A := by
      obtain ⟨y,rfl⟩ := e.symm.surjective x
      rw [Equiv.apply_symm_apply]
      exact mem_map' (f := e.symm.toEmbedding)
    let J := fun x y => G (e x) (e y)
    have full : ForestAfter J B := ForestAfter.pull e mem (fun _ _ => Iff.rfl) forest
    have keep : ForestAfter (lifted r) B := by
      intro S ne live
      obtain ⟨x,mx,leaf⟩ := full S ne live
      exact ⟨x,mx,fun y my z mz a b => leaf y my z mz (sub x y a) (sub x z b)⟩
    refine (feedback_pairs r).1.trans ((feedback_le keep).trans_eq ?_)
    unfold B
    exact (Finset.card_map (s := A) e.symm.toEmbedding).trans num

end HasseJump.PairProjection
