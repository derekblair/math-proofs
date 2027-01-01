import MathProofs.HasseJump.ExpressionHasse

/-! # Jump queries from the order via a minimum undirected palette

Each statement uses the same prepared tape. The rank is that of the
actual bump set. An index does not distinguish different realizing
lists of a single maximum set.
-/

namespace HasseJump.Clique.Search
open HasseTreedepth Param Slots.Syntax
open Binary (Word)
open scoped Classical
noncomputable section

variable (P : Poset)

theorem report_spec :
    let out := Orientation.report (prepare P)
    out.1.map Binary.value = (List.range (P.code.N+1)).map (fun j =>
      (Finset.univ.filter fun S => Feasible (coversB P.code.rel) S ∧ cardRel S = j).card) ∧
    out.2 = jumpNumber P ∧
    ∃ w ∈ minJumpExts (R := P.code.rel) Finset.univ,
      Orientation.firstList (prepare P) = w.map Fin.val := by
  obtain ⟨t,p,e,_⟩ := prepare_spec P
  rw [e]
  have h := Orientation.report_eq (P := P) p
  exact ⟨h.1,h.2,Orientation.first_correct (P := P) p⟩

theorem conditioned_spec (w : Word) :
    (Orientation.conditioned (prepare P,w)).map Binary.value =
      (List.range (P.code.N+1)).map fun j =>
        (PrefixRank.fiber Slots.bit (Slots.atSize (coversB P.code.rel) j)
          (prefixRequest P.code.N w)).card := by
  obtain ⟨t,p,e,_⟩ := prepare_spec P
  rw [e]
  exact Orientation.conditioned_eq (P := P) p w

theorem rank_seek {j : ℕ} (hj : j ≤ P.code.N) {S : Fin P.code.N → Fin P.code.N → Bool}
    (mem : S ∈ Slots.atSize (coversB P.code.rel) j) :
    let bits := (Slots.questions (List.finRange P.code.N)).map fun q => Slots.bit q S
    let i := (Orientation.indexWalk (prepare P,(false,j),false,bits)).2
    Binary.value i < (Slots.atSize (coversB P.code.rel) j).card ∧
      Slots.Machine.relation P.code.N (Slots.Machine.run (P.code,
        (Orientation.indexWalk (prepare P,(false,j),true,i)).1)) = S := by
  obtain ⟨t,p,e,_⟩ := prepare_spec P
  rw [e]
  exact Orientation.rank_seek (P := P) p hj mem

theorem seek_rank {j : ℕ} (hj : j ≤ P.code.N) (i : Word)
    (hi : Binary.value i < (Slots.atSize (coversB P.code.rel) j).card) :
    let bits := (Orientation.indexWalk (prepare P,(false,j),true,i)).1
    let S := Slots.Machine.relation P.code.N (Slots.Machine.run (P.code,bits))
    S ∈ Slots.atSize (coversB P.code.rel) j ∧
      Binary.value (Orientation.indexWalk (prepare P,(false,j),false,
        (Slots.questions (List.finRange P.code.N)).map fun q => Slots.bit q S)).2 =
          Binary.value i := by
  obtain ⟨t,p,e,_⟩ := prepare_spec P
  rw [e]
  exact Orientation.seek_rank (P := P) p hj i hi

theorem vertices_spec (i : Word) (hi : Binary.value i < (Orientation.optima P).card) :
    ∃ w ∈ minJumpExts (R := P.code.rel) Finset.univ,
      Orientation.vertices (prepare P,i) = w.map Fin.val ∧
      Orientation.bumpRank P w = Binary.value i ∧
      Binary.value (Orientation.indexWalk (prepare P,(true,0),false,
        Orientation.bumpFlags P w)).2 = Binary.value i := by
  obtain ⟨t,p,e,_⟩ := prepare_spec P
  rw [e]
  obtain ⟨w,m,out,rank⟩ := Orientation.vertices_correct (P := P) p i hi
  exact ⟨w,m,out,rank,(Orientation.rank_actual (P := P) p w).trans rank⟩

theorem presentation_independent {k : ℕ} {t : Term (Fin P.code.N) (Fin k)}
    (h : t.Presents false (und (Covers P.code.rel))) (i : Word) :
    Orientation.vertices (prepare P,i) = Orientation.vertices (Orientation.input P t,i) := by
  obtain ⟨u,p,e,_⟩ := prepare_spec P
  rw [e,Orientation.vertices_eq (P := P) p,Orientation.vertices_eq (P := P) h]

end
end HasseJump.Clique.Search
