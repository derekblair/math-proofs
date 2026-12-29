import MathProofs.DyadicRank.StoredWordCursor

/-! A cursor can reach the row length, including the full dyadic
range. Keep the carry then. Only live rows can increment again. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
variable {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}

def frame (j : Fin n) (L : I → List (Fin n)) (z : I → ℕ) :=
  let a := peel j (window L z)
  let t := tick n z a.1
  (a.1,t.1,a.2.2+t.2)

theorem frame_spec (j : Fin n) (L : I → List (Fin n)) (z : I → ℕ)
    (hl : ∀ i, (L i).length ≤ n) :
    let a := peel j (suffix L z)
    let t := frame j L z
    t.1 = a.1 ∧ suffix L t.2.1 = a.2.1 ∧ t.2.2 = a.2.2+a.1.card*width n := by
  let u := (peel j (suffix L z)).1
  have hm (i : I) : i ∈ u ↔ (test j (suffix L z i)).1 = true := by simp [u,peel]
  have hz : ∀ i ∈ u, z i < n := by
    intro i hi
    refine lt_of_lt_of_le (lt_of_not_ge ?_) (hl i)
    intro h
    have he : suffix L z i = [] := List.drop_eq_nil_iff.mpr h
    have ht := (hm i).mp hi
    simp [he,test] at ht
  have hu : (peel j (window L z)).1 = u := by simp only [u,peel,test_window]
  have hc : (peel j (window L z)).2.2 = (peel j (suffix L z)).2.2 := by
    simp only [peel,test_window]
  dsimp only [frame]
  rw [hu,hc,tick_spec n z u hz]
  refine ⟨rfl,?_,rfl⟩
  funext i
  change (L i).drop (if i ∈ u then z i+1 else z i) =
    if (test j (suffix L z i)).1 then (suffix L z i).tail else suffix L z i
  by_cases hi : i ∈ u
  · rw [ite_eq_left hi,ite_eq_left ((hm i).mp hi)]
    exact List.tail_drop.symm
  · rw [ite_eq_right hi,ite_eq_right (mt (hm i).mpr hi)]
    rfl

end DyadicRank.StoredStream
