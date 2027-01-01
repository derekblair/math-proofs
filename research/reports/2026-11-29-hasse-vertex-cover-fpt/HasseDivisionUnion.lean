import HasseDivisionGap
import HasseIssuedBounds
import HasseGapSelection

/-! Count the union with an earlier schedule, keeping any overlaps
within that schedule. A new span must actually be a missing interval.
The proof works for any prefix of the 49 division gaps. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open Replay.Batch.Issued
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def windows (n : ℕ) := (List.range n).flatMap fun k => Tandem.adjacent (cut k) 32

private theorem step (n : ℕ) :
    windows (n+1) = windows n ++ Tandem.adjacent (cut n) 32 := by
  rewrite [windows,List.range_succ,List.flatMap_append,List.flatMap_singleton]; rfl

theorem inside {n i : ℕ} (le : n ≤ 49) :
    Contains (windows n) i ↔ ∃ k < n, left k ≤ i ∧ i < right k := by
  induction n with
  | zero => simp [Contains,windows]
  | succ n ih =>
    obtain ⟨a,b⟩ := endpoints n le
    rw [step,contains_append,ih (by omega),Tandem.adjacent_iff (increasing n),a,b]
    constructor
    · rintro (⟨k,h,hit⟩ | hit)
      · exact ⟨k,by omega,hit⟩
      · exact ⟨n,by omega,hit⟩
    · rintro ⟨k,h,hit⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
      · exact Or.inl ⟨k,lt,hit⟩
      · exact Or.inr hit

private theorem earlier {j k : ℕ} (lt : j < k) (le : k ≤ 49) : right j < left k := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨_,_,_,_,pos,next,_⟩ := address k le
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact (ih lt (by omega)).trans (pos.trans next)
    · exact next

variable {stop prior n : ℕ} {xs : Ranges}

private theorem bounded (le : n ≤ 49) (old : count stop xs = some prior)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs) :
    ∀ r ∈ windows n, r.1 ≤ r.2 ∧ r.2 ≤ stop := by
  intro r hr
  obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hr
  have lt := List.mem_range.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have bound := ((gaps_exact old).1.bounds (holes k lt)).2.2
  have endAt : cut k 32 ≤ stop := (endpoints k (lt.trans_le le)).2.le.trans bound
  exact ⟨increasing k (Nat.le_succ j),
    (increasing k (Nat.succ_le_of_lt (List.mem_range.mp hj))).trans endAt⟩

theorem gain (le : n ≤ 49) (old : count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs) :
    count stop (xs ++ windows n) = some (prior + total n) := by
  induction n with
  | zero => simpa [windows,total] using old
  | succ n ih =>
    have prev := ih (by omega) (fun k lt => holes k (by omega))
    obtain ⟨s,_,size,mem⟩ := count_exact prev
    obtain ⟨m,ok⟩ := count_bounded (limit := stop) (xs := xs ++ windows (n+1)) (by
      intro r hr
      rcases List.mem_append.mp hr with a | b
      · exact valid r a
      · exact bounded le old holes r b)
    obtain ⟨t,_,card,hit⟩ := count_exact ok
    have fresh : Disjoint s (Finset.Ico (left n) (right n)) := by
      rw [Finset.disjoint_left]
      intro i hs hi
      obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
      rcases (contains_append _ _ i).mp ((mem i).mp hs) with orig | add
      · have miss : Contains (gaps stop xs) i := ⟨_,holes n (Nat.lt_succ_self n),lo,up⟩
        exact (((gaps_exact old).2 i).mp miss).2 orig
      · obtain ⟨k,lt,_,endAt⟩ := (inside (n := n) (by omega)).mp add
        exact (not_lt.mpr lo) (endAt.trans (earlier lt (by omega)))
    have eq : t = s ∪ Finset.Ico (left n) (right n) := by
      ext i
      rw [hit,Finset.mem_union,mem,Finset.mem_Ico,step,← List.append_assoc,
        contains_append (xs ++ windows n),Tandem.adjacent_iff (increasing n),
        (endpoints n le).1,(endpoints n le).2]
    have more : total (n+1) = total n + (right n-left n) := by
      unfold total
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    rw [ok,← card,eq,Finset.card_union_of_disjoint fresh,size,Nat.card_Ico,more,Nat.add_assoc prior]

/-- Inherit the old prediction on its union and supply 793 elsewhere.
Requiring actual acceptance at each start prevents a list of clock
positions alone from serving as a certificate. -/
theorem credited {I : HasseVertexCoverFPT.Input} {keep : ℕ → Bool}
    (le : n ≤ 49) (a b : ℕ) (want : ℕ → ℕ)
    (old : Tandem.credited I a b stop want xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs)
    (passed : ∀ k < n, ∃ p : Recorder I keep, accepts p k = true) :
    ∃ predict, Tandem.credited I a b stop predict (xs ++ windows n) = some (prior+total n) := by
  classical
  unfold Tandem.credited at old
  split at old
  · rename_i good
    let predict := fun i => if Contains xs i then want i else 793
    have test : Tandem.checkRanges I a b predict (xs ++ windows n) = true := by
      rw [Tandem.check_ranges]
      intro i mem
      by_cases prev : Contains xs i
      · rw [show predict i = want i from ite_eq_left prev]
        exact (Tandem.check_ranges I a b want xs).mp good i prev
      · have more := ((contains_append _ _ i).mp mem).resolve_left prev
        obtain ⟨k,lt,lo,hi⟩ := (inside le).mp more
        obtain ⟨p,pass⟩ := passed k lt
        obtain ⟨x,_,_,word,_,code⟩ := live p k (lt.trans_le le) pass a (i-left k) (by omega)
        rw [Nat.add_sub_of_le lo,word] at code
        rw [show predict i = 793 from ite_eq_right prev,code]
    exact ⟨predict,by rw [Tandem.credited,ite_eq_left test,gain le old valid holes]⟩
  · contradiction

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
