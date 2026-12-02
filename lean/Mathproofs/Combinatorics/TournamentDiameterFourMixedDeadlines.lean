import Mathproofs.Combinatorics.TournamentDiameterFourOneSided

/-! The two real median half-windows and their ranked arm positions. -/

namespace Sumner.DiameterFour

open Sumner.MedianOrders
open Sumner.SignedWing (Frame)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem actualInPoolCount (c : V) (l : List V) (nd : l.Nodup) :
    (inPool A l.toFinset c).card = toCount A c l := by
  rw [inPool,List.filter_toFinset]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun z => decide (A z c)) nd)

private theorem actualOutPoolCount (c : V) (l : List V) (nd : l.Nodup) :
    (outPool A l.toFinset c).card = fromCount A c l := by
  rw [outPool,List.filter_toFinset]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun z => decide (A c z)) nd)

/-- The ranks need not be sorted by their actual images. Their nested
    median pools force the stated physical deadlines and disjointness.
    Rank zero is measured outward from the actual center on either side. -/
theorem median_middle_both_deadlines (T : Tournament A) {a b L R : ℕ}
    (F : Frame A (2*(a+b)) L R) (ha : 0 < a) :
    ∃ c : V, ∃ before after : List V, ∃ src : Fin a ↪ V, ∃ snk : Fin b ↪ V,
      F.middle = before ++ c :: after ∧
      before.length = 2*a-1 ∧ after.length = 2*b ∧
      (∀ i, src i ∈ before.drop (before.length-(2*i.val+1)) ∧ A (src i) c) ∧
      (∀ i, snk i ∈ after.take (2*i.val+1) ∧ A c (snk i)) := by
  let j := 2*a-1
  have hj : j < F.middle.length := by
    have sz := F.mLength
    dsimp [j]
    omega
  let c := F.middle[j]'hj
  let left := F.middle.take j
  let right := F.middle.drop (j+1)
  have split : F.middle = left ++ c :: right := by
    calc
      F.middle = F.middle.take j ++ F.middle.drop j :=
        (List.take_append_drop _ _).symm
      _ = _ := congrArg (fun t => F.middle.take j ++ t)
        (List.drop_eq_getElem_cons hj)
  have lLen : left.length = 2*a-1 := by
    change (F.middle.take j).length = _
    rw [List.length_take,min_eq_left hj.le]
  have rLen : right.length = 2*b := by
    change (F.middle.drop (j+1)).length = _
    rw [List.length_drop]
    have sz := F.mLength
    dsimp [j]
    omega
  have nd : (left ++ c :: right).Nodup := split ▸ F.simple.of_append_right.of_append_left
  have noCenter : c ∉ left ++ right := (List.nodup_middle.mp nd).notMem
  have leftNd : left.Nodup := nd.of_append_left
  have rightNd : right.Nodup := nd.of_append_right.of_cons
  let pin (i : Fin a) := inPool A (left.drop (left.length-(2*i.val+1))).toFinset c
  let pout (i : Fin b) := outPool A (right.take (2*i.val+1)).toFinset c
  have leftRoom (i : Fin a) : i.val+1 ≤ (pin i).card := by
    let someLeft := left.take (left.length-(2*i.val+1))
    let tail := left.drop (left.length-(2*i.val+1))
    have hs : someLeft ++ tail = left := List.take_append_drop _ _
    have nt : tail.Nodup := by
      have h := leftNd
      rw [← hs] at h
      exact h.of_append_right
    have ct : c ∉ tail := by
      intro hc
      apply noCenter
      apply List.mem_append.mpr
      left
      rw [← hs]
      exact List.mem_append.mpr (Or.inr hc)
    have lt : tail.length = 2*i.val+1 := by
      change (left.drop (left.length-(2*i.val+1))).length = _
      rw [List.length_drop,lLen]
      have hi := i.isLt
      omega
    have mf : MaxForward A ((F.left ++ someLeft) ++ ((tail ++ [c]) ++ (right ++ F.right))) := by
      simpa only [split,← hs,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using F.optimal
    have cnt := maxForward_last A T c tail ct
      (maxForward_interval A (F.left ++ someLeft) (tail ++ [c]) (right ++ F.right) mf)
    rw [lt,← actualInPoolCount A c tail nt] at cnt
    change 2*i.val+1 ≤ 2*(pin i).card at cnt
    omega
  have rightRoom (i : Fin b) : i.val+1 ≤ (pout i).card := by
    let front := right.take (2*i.val+1)
    let suffix := right.drop (2*i.val+1)
    have hs : front ++ suffix = right := List.take_append_drop _ _
    have np : front.Nodup := by
      have h := rightNd
      rw [← hs] at h
      exact h.of_append_left
    have cp : c ∉ front := by
      intro hc
      apply noCenter
      apply List.mem_append.mpr
      right
      rw [← hs]
      exact List.mem_append.mpr (Or.inl hc)
    have lp : front.length = 2*i.val+1 := by
      change (right.take (2*i.val+1)).length = _
      rw [List.length_take,min_eq_left (by
        rw [rLen]
        have hi := i.isLt
        omega)]
    have mf : MaxForward A ((F.left ++ left) ++ ((c::front) ++ (suffix ++ F.right))) := by
      simpa only [split,← hs,List.append_assoc,List.cons_append] using F.optimal
    have cnt := maxForward_first A T c front cp
      (maxForward_interval A (F.left ++ left) (c::front) (suffix ++ F.right) mf)
    rw [lp,← actualOutPoolCount A c front np] at cnt
    change 2*i.val+1 ≤ 2*(pout i).card at cnt
    omega
  obtain ⟨src,js⟩ := choose_ranked_representatives a pin leftRoom
  obtain ⟨snk,jt⟩ := choose_ranked_representatives b pout rightRoom
  refine ⟨c,left,right,src,snk,split,lLen,rLen,?_,?_⟩
  · intro i
    have hm := Finset.mem_filter.mp (js i)
    exact ⟨List.mem_toFinset.mp hm.1,hm.2⟩
  · intro i
    have hm := Finset.mem_filter.mp (jt i)
    exact ⟨List.mem_toFinset.mp hm.1,hm.2⟩

#print axioms Sumner.DiameterFour.median_middle_both_deadlines
end Sumner.DiameterFour
