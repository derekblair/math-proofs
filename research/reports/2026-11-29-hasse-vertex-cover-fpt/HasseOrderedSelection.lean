import HassePacketSelection

/-! Match requests in order, consuming one receipt per match. A skipped
receipt costs no word tally. An exhausted table rejects a pending request. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def removeOrdered (z : ℕ) : List Receipt → Issued.Ranges → Option (List Receipt)
  | rows, [] => some rows
  | [], _ :: _ => none
  | x :: xs, r :: rs =>
    if x.1 = r then
      if (frequency z x).2 = r.2-r.1 then removeOrdered z xs rs else none
    else (removeOrdered z xs (r :: rs)).map (x :: ·)

private theorem absent {xs : List Receipt} {ys : Issued.Ranges} {z : ℕ} {r : ℕ × ℕ}
    (fresh : r ∉ xs.map Prod.fst) (ok : confirms z xs ys = true) : r ∉ ys := by
  intro mem
  simp only [confirms,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨x,hx,same⟩ := List.mem_map.mp (ok r mem)
  exact fresh (List.mem_map.mpr ⟨x,hx,congrArg Prod.fst same⟩)

private theorem skip_head {x : Receipt} {xs : List Receipt} {ys : Issued.Ranges} {z : ℕ}
    (ok : confirms z xs ys = true) : confirms z (x :: xs) ys = true := by
  simp only [confirms,List.all_eq_true,decide_eq_true_eq,List.map_cons] at ok ⊢
  exact fun r hr => List.mem_cons_of_mem _ (ok r hr)

/-- A single pass suffices to establish the old membership test,
distinctness of all requests, and the exact list of retained packets. -/
theorem removeOrdered_spec {rows kept : List Receipt} {ys : Issued.Ranges} {z : ℕ}
    (unique : (rows.map Prod.fst).Nodup) (ok : removeOrdered z rows ys = some kept) :
    ys.Nodup ∧ confirms z rows ys = true ∧ kept = without ys rows := by
  induction rows generalizing ys kept with
  | nil =>
    cases ys with
    | nil =>
      rw [removeOrdered,Option.some.injEq] at ok
      subst kept
      simp [confirms,without]
    | cons => simp [removeOrdered] at ok
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    cases ys with
    | nil =>
      rw [removeOrdered,Option.some.injEq] at ok
      subst kept
      simp [confirms,without,Issued.selectedGap]
    | cons r rs =>
      rw [removeOrdered] at ok
      by_cases same : x.1 = r
      · subst r
        rw [ite_eq_left rfl] at ok
        split at ok
        · rename_i count
          obtain ⟨nd,pass,rest⟩ := ih unique.2 ok
          refine ⟨List.nodup_cons.mpr ⟨absent unique.1 pass,nd⟩,?_,?_⟩
          · have tail := skip_head (x := x) pass
            simp only [confirms,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
            refine ⟨List.mem_map.mpr ⟨x,List.mem_cons_self,?_⟩,tail⟩
            exact Prod.ext rfl count
          · rw [rest,without,without,List.filter_cons]
            rw [ite_eq_right (by simp [Issued.selectedGap])]
            apply List.filter_congr
            intro y hy
            have ne : y.1 ≠ x.1 := fun e => unique.1 (List.mem_map.mpr ⟨y,hy,e⟩)
            simp [Issued.selectedGap,ne]
        · contradiction
      · rw [ite_eq_right same,Option.map_eq_some_iff] at ok
        obtain ⟨tail,found,rfl⟩ := ok
        obtain ⟨nd,pass,rest⟩ := ih unique.2 found
        have miss := absent unique.1 pass
        refine ⟨nd,skip_head pass,?_⟩
        rw [rest,without,without,List.filter_cons]
        rw [ite_eq_left (by simp only [Issued.selectedGap,decide_eq_false miss,Bool.not_false])]

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
