import HasseEdgeCurves

/-! Larger grid minors on sorted row sets. A column selection of size d
needs the d-row sets for the raw determinant and the (d+1)-row sets for
the augmented determinant. The latter need only one orientation here. -/
namespace HasseCounting.Stack.Minor
open Grid Odometer
set_option maxRecDepth 5000

def extraTable (ps rs : List ℕ) (t i j : ℕ) : ℤ :=
  if j = ps.length then 1 else sub (pt (acceptZ 2) powerZ t) rs ps i j

def checkLargeRows (ps : List ℕ) : Bool :=
  let n := ps.length
  ((List.range 6).sublistsLen n).all (fun qs =>
    checkLargeCurve n (fun t => sub (pt (acceptZ 2) powerZ t) qs ps)) &&
  ((List.range 6).sublistsLen (n+1)).all (fun rs =>
    checkLargeCurve (n+1) (extraTable ps rs))

private def mask (j : ℕ) :=
  let ps := picks (unrank 2 10 j) 0 10
  if 2 < ps.length ∧ ps.length ≤ 6 then checkLargeRows ps else true

-- Four masks per reduction. Separate declarations bound the number of
-- reductions per proof even on the groups with many order-six minors.
private def batch (b : ℕ) := (List.range 4).all fun k => mask (4*b+k)

set_option maxHeartbeats 32000000
private theorem group0 (i : Fin 16) : batch (16*0+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group1 (i : Fin 16) : batch (16*1+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group2 (i : Fin 16) : batch (16*2+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group3 (i : Fin 16) : batch (16*3+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group4 (i : Fin 16) : batch (16*4+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group5 (i : Fin 16) : batch (16*5+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group6 (i : Fin 16) : batch (16*6+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group7 (i : Fin 16) : batch (16*7+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group8 (i : Fin 16) : batch (16*8+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group9 (i : Fin 16) : batch (16*9+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group10 (i : Fin 16) : batch (16*10+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group11 (i : Fin 16) : batch (16*11+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group12 (i : Fin 16) : batch (16*12+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group13 (i : Fin 16) : batch (16*13+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group14 (i : Fin 16) : batch (16*14+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group15 (i : Fin 16) : batch (16*15+i.val) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000

private theorem all_batches (g i : Fin 16) : batch (16*g.val+i.val) = true := by
  fin_cases g
  · exact group0 i
  · exact group1 i
  · exact group2 i
  · exact group3 i
  · exact group4 i
  · exact group5 i
  · exact group6 i
  · exact group7 i
  · exact group8 i
  · exact group9 i
  · exact group10 i
  · exact group11 i
  · exact group12 i
  · exact group13 i
  · exact group14 i
  · exact group15 i

private theorem checked_mask (j : ℕ) (hj : j < 1024) : mask j = true := by
  have h : batch (16*(j/64) + (j/4)%16) = true :=
    all_batches ⟨j/64, by omega⟩ ⟨(j/4)%16, by omega⟩
  unfold batch at h
  have ok : mask (4*(16*(j/64) + (j/4)%16) + j%4) = true :=
    List.all_eq_true.mp h (j%4) (List.mem_range.mpr (by omega))
  rwa [show 4*(16*(j/64) + (j/4)%16) + j%4 = j by omega] at ok

theorem edge_large_rows (w : List ℕ) (len : w.length = 16) (bits : ∀ d ∈ w, d < 2)
    (lo : 2 < (picks w 0 10).length) (hi : (picks w 0 10).length ≤ 6) :
    checkLargeRows (picks w 0 10) = true := by
  have dim : (w.take 10).length = 10 := by simp [len]
  have ds : ∀ d ∈ w.take 10, d < 2 := fun d h => bits d (List.mem_of_mem_take h)
  have idx := rank_lt ds
  rw [dim] at idx
  have ok := checked_mask _ idx
  have columns : picks (w.take 10) 0 10 = picks w 0 10 := by
    unfold picks
    refine List.filter_congr fun i hi' => ?_
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (List.mem_range.mp hi')]
  have same := unrank_rank ds
  rw [dim] at same
  simpa only [mask, same, columns, ite_eq_left (And.intro lo hi)] using ok

end HasseCounting.Stack.Minor
