import HasseProbeReceipt
import HasseIssuedBounds
import HasseGapFrontier

/-! Arithmetic of a restart within a scan. The old windows and the
calculated cuts determine the count at every boundary. The untested
tail is a whole gap until the final cut, when it disappears. This
statement about intervals does not establish any native observation. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer.Scan
open Replay.Batch.Issued

variable {s : Scan} {stop prior : ℕ} {xs : Ranges}

def windows (s : Scan) (k : ℕ) : Ranges :=
  (List.range k).map fun j => (s.clock j,s.clock (j+1))

theorem covered (ok : s.Valid) (k i : ℕ) :
    Contains (s.windows k) i ↔ s.start ≤ i ∧ i < s.clock k := by
  have mono : Monotone s.clock := (strictMono_nat_of_lt_succ (s.increasing ok)).monotone
  induction k with
  | zero => simp [windows,Contains,(s.ends ok).1]
  | succ k ih =>
    have first := mono (Nat.zero_le k)
    rw [(s.ends ok).1] at first
    have step := s.increasing ok k
    rw [show s.windows (k+1) = s.windows k ++ [(s.clock k,s.clock (k+1))] by
      simp only [windows,List.range_succ,List.map_append,List.map_singleton],
      contains_append,contains_cons]
    refine (or_congr ih Iff.rfl).trans ?_
    have empty : ¬ Contains [] i := by simp [Contains]
    rw [or_iff_left empty]
    omega

theorem restart (ok : s.Valid) (old : count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (gap : bracketed stop xs s.start (s.clock s.parts) = true)
    {k : ℕ} (last : k ≤ s.parts) :
    let next := xs ++ s.windows k
    count stop next = some (prior+s.offset k) ∧
      (bracketed stop next (s.clock k) (s.clock s.parts) = true ↔ k < s.parts) := by
  intro next
  have mono : StrictMono s.clock := strictMono_nat_of_lt_succ (s.increasing ok)
  have first := mono.monotone (Nat.zero_le k)
  rw [(s.ends ok).1] at first
  obtain ⟨_,limit,left,right,clear⟩ := (gap_iff old).mp ((bracketed_iff old).mp gap)
  have stopAt := (mono.monotone last).trans limit
  obtain ⟨n,now⟩ := count_bounded (limit := stop) (xs := next) (by
    intro r hr
    rcases List.mem_append.mp hr with early | late
    · exact valid r early
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp late
    exact ⟨(s.increasing ok j).le,(mono.monotone (List.mem_range.mp hj)).trans stopAt⟩)
  have hit (i : ℕ) : Contains next i ↔ Contains xs i ∨ s.start ≤ i ∧ i < s.clock k := by
    rw [contains_append,covered ok]
  constructor
  · obtain ⟨u,_,size,before⟩ := count_exact old
    obtain ⟨v,_,after,inside⟩ := count_exact now
    have disjoint : Disjoint u (Finset.Ico s.start (s.clock k)) := by
      rw [Finset.disjoint_left]
      intro i mem fresh
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp fresh
      exact clear i a (b.trans_le (mono.monotone last)) ((before i).mp mem)
    have union : v = u ∪ Finset.Ico s.start (s.clock k) := by
      ext i
      rw [inside,hit,Finset.mem_union,before,Finset.mem_Ico]
    rw [now,← after,union,Finset.card_union_of_disjoint disjoint,size,Nat.card_Ico,
      clock,Nat.add_sub_cancel_left]
  · rw [bracketed_iff now,gap_iff now]
    constructor
    · exact fun h => mono.lt_iff_lt.mp h.1
    · intro lt
      refine ⟨mono lt,limit,?_,right.imp_right (fun h => (hit _).mpr (.inl h)),?_⟩
      · by_cases eq : s.clock k = s.start
        · rw [eq]
          exact left.imp_right (fun h => (hit _).mpr (.inl h))
        · exact .inr ((hit _).mpr (.inr ⟨by omega,by omega⟩))
      · intro i low high
        rw [hit]
        exact not_or.mpr ⟨clear i (first.trans low) high,fun h => (not_lt.mpr low) h.2⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer.Scan
