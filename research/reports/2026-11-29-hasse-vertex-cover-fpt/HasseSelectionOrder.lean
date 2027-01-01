import HasseOrderedSelection
import HasseProbeCount

/-! The ordered reader succeeds exactly on subsequences of whole gaps
with the prescribed word throughout. Neither containment in a larger gap
nor two matching frequencies in the opposite order suffice. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {rows kept : List Receipt} {ys : Issued.Ranges} {z : ℕ}

theorem request_order (ok : removeOrdered z rows ys = some kept) :
    ys.Sublist (rows.map Prod.fst) := by
  induction rows generalizing ys kept with
  | nil =>
    cases ys with
    | nil => exact List.Sublist.refl _
    | cons => simp [removeOrdered] at ok
  | cons x xs ih =>
    rw [List.map_cons]
    cases ys with
    | nil => exact List.nil_sublist _
    | cons r rs =>
      rw [removeOrdered] at ok
      split at ok
      · rename_i same
        subst r
        split at ok
        · exact List.cons_sublist_cons.mpr (ih ok)
        · contradiction
      · obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp ok
        exact (ih h).cons _

private theorem accept (ordered : ys.Sublist (rows.map Prod.fst))
    (good : ∀ x ∈ rows, x.1 ∈ ys → (frequency z x).2 = x.1.2-x.1.1) :
    ∃ out, removeOrdered z rows ys = some out := by
  induction rows generalizing ys with
  | nil =>
    have empty := List.eq_nil_of_sublist_nil ordered
    subst ys
    exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at ordered
    cases ys with
    | nil => exact ⟨x :: xs,rfl⟩
    | cons r rs =>
      by_cases same : x.1 = r
      · subst r
        rw [removeOrdered,ite_eq_left rfl,ite_eq_left (good x List.mem_cons_self List.mem_cons_self)]
        apply ih (List.cons_sublist_cons.mp ordered)
        exact fun y hy mem => good y (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ mem)
      · have later : (r :: rs).Sublist (xs.map Prod.fst) := by
          rcases List.sublist_cons_iff.mp ordered with h | ⟨_,eq,_⟩
          · exact h
          · exact (same (List.cons.inj eq).1.symm).elim
        obtain ⟨tail,hit⟩ := ih later (fun y hy => good y (List.mem_cons_of_mem _ hy))
        exact ⟨x :: tail,by rw [removeOrdered,ite_eq_right same,hit,Option.map_some]⟩

theorem removeOrdered_iff {I : Input} {stop : ℕ} {cuts : Issued.Ranges}
    (eq : rows.map decode = cuts.map (reference I))
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop cuts) (z a b : ℕ) :
    (∃ out, removeOrdered z rows ys = some out) ↔
      ys.Sublist cuts ∧ ∀ r ∈ ys, Tandem.checkInterval I a b (fun _ => z) r = true := by
  have spans := (ordered eq 0 fits order).1
  constructor
  · rintro ⟨out,ok⟩
    have nd : (rows.map Prod.fst).Nodup := by rw [spans]; exact DivisionGaps.unique_ranges order
    have pass := (removeOrdered_spec nd ok).2.1
    exact ⟨by rw [← spans]; exact request_order ok,
      fun r hr => ((confirms_iff eq fits order z a b ys).mp pass r hr).2⟩
  · rintro ⟨sub,words⟩
    refine accept (rows := rows) (ys := ys) (z := z) (by rw [spans]; exact sub) ?_
    intro x hx hr
    have mem : frequency z x ∈ rows.map (frequency z) := List.mem_map.mpr ⟨x,hx,rfl⟩
    rw [frequencies eq z] at mem
    obtain ⟨r,_,same⟩ := List.mem_map.mp mem
    have idRange : r = x.1 := congrArg Prod.fst same
    subst r
    have bound := (order.bounds (sub.subset hr)).2.2.trans fits
    exact (congrArg Prod.snd same).symm.trans ((GapFrequency.full_iff z a b bound).mpr (words x.1 hr))

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
