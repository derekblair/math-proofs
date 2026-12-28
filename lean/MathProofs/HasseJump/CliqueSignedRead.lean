import MathProofs.HasseJump.CliqueSignedBatch

/-! # Matrix validation, inverse indices and vertex output

The optimum concerns the selected edges. Additional bumps in the
realizing list can have negative weight.
-/

namespace HasseJump.Clique.Biclique
open HasseTreedepth Param CountProgram
open Targets (Weights signed indexed)
open Binary (Word value pairs)
open SignedDecisions (Selection bit mem_winners)

variable (P : Poset) (w : Weights)

theorem realize (S : Selection (Fin P.code.N)) (win : S ∈ family P w) :
    ∃ u ∈ exts P.code.rel Finset.univ,
      Refinement.finish P.code (square S) = u.map Fin.val ∧
      ∀ x y, S x y = true → selOf P.code.rel (posUnder u) x y = true := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  have ok := ((mem_winners (signed P.code.N w) P.code.rel S).mp win).1
  obtain ⟨hw,adj⟩ := Refinement.realize_correct (List.finRange P.code.N)
    (List.nodup_finRange _) (by simp) ok
  refine ⟨_,hw,?_,adj⟩
  have cell (x y : Fin P.code.N) : (square S).getD (x.val * P.code.N + y.val) false =
      S x y := by
    simpa [square,pairs,bit] using! Binary.product_cell (List.finRange P.code.N)
      (List.finRange P.code.N) (fun e => S e.1 e.2) x.val y.val (by simp) (by simp)
  have hv : (List.finRange P.code.N).map Fin.val = List.range P.code.N := by
    apply List.ext_getElem <;> simp
  have ord (i j : Fin P.code.N) :
      entry (rowsOf P.code.lt) i j = decide (P.code.rel i j) := by
    rw [entry_rowsOf P.code i.isLt j.isLt]
    exact Bool.eq_iff_iff.mpr decide_eq_true_iff.symm
  rw [Refinement.finish,← hv,Binary.map_realize Fin.val Fin.val_injective]
  simp only [ord,entry_coverRows,cell] <;> rfl

theorem reject_matrix (z : Word) (h : ¬ ∃ S ∈ family P w, z = square S) :
    rank (pack (P,w)) z = (false,[]) := by
  have no := Bool.eq_false_iff.mpr (mt (member_iff P w z).mp h)
  rw [rank,no,Bool.cond_false]

theorem reject_index (i : Word) (h : (family P w).card ≤ value i) :
    seek (pack (P,w)) i = (false,[],[]) := by
  have no := Bool.eq_false_iff.mpr (mt (valid_iff P w i).mp (not_lt.mpr h))
  rw [seek,no,Bool.cond_false]

theorem rank_eq (S : Selection (Fin P.code.N)) (win : S ∈ family P w) :
    rank (pack (P,w)) (square S) = (true,(indexed (P,w) (false,square S)).2) := by
  have yes := (member_iff P w (square S)).mpr ⟨S,win,rfl⟩
  rw [rank,yes,Bool.cond_true] <;> rfl

theorem seek_eq (i : Word) (hi : value i < (family P w).card) :
    let z := (indexed (P,w) (true,i)).1
    seek (pack (P,w)) i = (true,z,Refinement.finish P.code z) := by
  have yes := (valid_iff P w i).mpr hi
  dsimp only
  rw [seek,yes,Bool.cond_true] <;> rfl

theorem round_trip (S : Selection (Fin P.code.N)) (win : S ∈ family P w) :
    let q := pack (P,w)
    let r := rank q (square S)
    r.1 = true ∧ value r.2 < (family P w).card ∧
      seek q r.2 = (true,square S,Refinement.finish P.code (square S)) := by
  obtain ⟨lt,eq⟩ := (Targets.indexed_spec P w).1 S win
  change (indexed (P,w) (true,(indexed (P,w) (false,square S)).2)).1 = square S at eq
  dsimp only
  rw [rank_eq P w S win]
  refine ⟨rfl,lt,?_⟩
  exact (seek_eq P w _ lt).trans
    (congrArg (fun z => (true,z,Refinement.finish P.code z)) eq)

theorem output_spec (i : Word) (hi : value i < (family P w).card) :
    let q := pack (P,w)
    ∃ S ∈ family P w, value (rank q (square S)).2 = value i ∧
      ∃ u ∈ exts P.code.rel Finset.univ,
        seek q i = (true,square S,u.map Fin.val) ∧
        ∀ x y, S x y = true → selOf P.code.rel (posUnder u) x y = true := by
  obtain ⟨S,win,r,eq⟩ := (Targets.indexed_spec P w).2 i hi
  change (indexed (P,w) (true,i)).1 = square S at eq
  obtain ⟨u,hu,list,adj⟩ := realize P w S win
  refine ⟨S,win,?_,u,hu,?_,adj⟩
  · rw [rank_eq P w S win]
    exact r
  · have out := seek_eq P w i hi
    dsimp only at out
    rw [eq,list] at out
    exact out

end HasseJump.Clique.Biclique
