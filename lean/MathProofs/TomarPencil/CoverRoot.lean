import MathProofs.TomarPencil.CoverAction
import MathProofs.TomarPencil.CoverMoves
import MathProofs.TomarPencil.CoverPart0At0
import MathProofs.TomarPencil.CoverPart0At1

/-! Reduction of the zero-parameter partition search. -/
namespace TomarPencil.Uniform.Cover
open Finset

theorem Catalog.prescribe {C : Catalog} (c : Sound C) (P : Choice C.B) (e : Cell) (j : ℕ)
    (h : C.Represents j (P.fiber e)) :
    ∃ g : Catalog.Assignment (C := C) P, j ∈ g.chosen := by
  obtain ⟨g⟩ := Catalog.assign c P
  let f (x : Cell) := if x = e then j else g.idx x
  have eq : f e = j := by simp [f]
  have correct x : C.Represents (f x) (P.fiber x) := by
    by_cases a : x = e
    · rwa [a,eq]
    simpa only [f,ite_eq_right a] using g.correct x
  exact ⟨⟨f,correct⟩,mem_image.mpr ⟨e,mem_univ _,eq⟩⟩

theorem Catalog.reduce {C : Catalog} (c : Sound C) (b : C.B.S.Valid)
    (moves : ℕ → Move) (h : every (fun j => !(C.X.row j).contains 0 ||
    ((moves j).check C j && decide ((moves j).dest ≤ 1))) C.trans.width = true)
    {t u : Word} (l : C.rooted 0 t = true) (r : C.rooted 1 u = true)
    (P : Choice C.B) : False := by
  obtain ⟨e,a,_⟩ := P.unique 0 (by decide)
  obtain ⟨g⟩ := Catalog.assign c P
  have v := every_at h (g.correct e).1
  have m := (g.members c e 0).mpr a
  simp only [List.contains_iff_mem.mpr m,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] at v
  obtain ⟨k,z,f⟩ := Move.ok c b (g.correct e).1 v.1
  have repr : C.Represents (moves (g.idx e)).dest ((z.act P).fiber e) := by
    refine ⟨k,fun i y => ?_⟩
    rw [show (C.trans.atRow i).testBit _ = true ↔ _ from c.verified.2 _ k i y]
    obtain ⟨i,rfl⟩ := z.f.surjective i
    exact (f i).trans ((g.members c e i).trans (under z.f).symm)
  obtain ⟨w,q⟩ := Catalog.prescribe c _ _ _ repr
  have d : (moves (g.idx e)).dest ≤ 1 := v.2
  rcases Nat.eq_zero_or_pos (moves (g.idx e)).dest with a|a
  · rw [a] at q
    exact Catalog.blocked c l w q
  rw [show (moves (g.idx e)).dest = 1 by omega] at q
  exact Catalog.blocked c r w q

namespace Case0

theorem impossible : Choice board → False :=
  Catalog.reduce sound (board.S.checked (Bool.and_eq_true _ _ |>.mp check_board).2)
    move check_moves checkAt0 checkAt1

end Case0
end TomarPencil.Uniform.Cover
