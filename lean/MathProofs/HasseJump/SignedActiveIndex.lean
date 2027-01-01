import MathProofs.HasseJump.SignedActivePacket

/-! # Inverse indices and realizing lists in the original order -/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram SignedDecisions
open Binary (Word value)
open Biclique (square)
open Targets (Source)

variable (x : Source)

private theorem returned {S : Selection (Fin x.1.code.N)} (h : S ∈ opt x)
    {i : Word} {v : List ℕ} (e : Biclique.seek (Biclique.pack (reduce x)) i =
      (true,square (readback (name x) S),v)) :
    recover (build x) i = (true,square S,Refinement.finish x.1.code (square S)) := by
  simp only [recover,build,e,Bool.cond_true,expand_eq x S h]

theorem round_trip {S : Selection (Fin x.1.code.N)} (h : S ∈ opt x) :
    let r := test (build x) (square S)
    r.1 = true ∧ value r.2 < (opt x).card ∧
      recover (build x) r.2 = (true,square S,Refinement.finish x.1.code (square S)) := by
  have win : readback (name x) S ∈ opt (reduce x) := (bijection x).1 h
  obtain ⟨yes,small,e⟩ := Biclique.round_trip (reduce x).1 (reduce x).2 _ win
  dsimp only
  rw [test_eq x h,count_eq x]
  exact ⟨yes,small,returned x h e⟩

theorem output_spec (i : Word) (h : value i < (opt x).card) :
    ∃ S ∈ opt x, value (test (build x) (square S)).2 = value i ∧
      ∃ u ∈ exts x.1.code.rel Finset.univ,
        recover (build x) i = (true,square S,u.map Fin.val) ∧
        ∀ a b, S a b = true → selOf x.1.code.rel (posUnder u) a b = true := by
  rw [count_eq x] at h
  obtain ⟨U,win,rank,v,_,result,_⟩ := Biclique.output_spec (reduce x).1 (reduce x).2 i h
  obtain ⟨S,hs,rfl⟩ := (bijection x).2.2 win
  obtain ⟨u,hu,list,bumps⟩ := Biclique.realize x.1 x.2 S hs
  refine ⟨S,hs,?_,u,hu,?_,bumps⟩
  · rw [test_eq x hs]
    exact rank
  · rw [returned x hs result,list]

end HasseJump.Clique.Active
