import HasseWidthPackets

/-! The strict reader compares lists in their original order. In particular,
an empty scratch entry differs from a missing one. Keep the keys throughout
prediction, even when some tapes never appear in a proposed action. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch

variable {K : Type} [DecidableEq K] {v w : File K} {k : K}

def namesOf (v : File K) := v.map Prod.fst

def Stable (v : File K) : Prop :=
  mapFile (Span.fixAt 0) v = v ∧ (namesOf v).Nodup

theorem read_set (k : K) (t : Tape) (v : File K) : read k (writeTape k t v) = t := by
  induction v with
  | nil => simp [writeTape,Replay.Batch.read]
  | cons p v ih =>
    obtain ⟨i,u⟩ := p
    by_cases h : k = i <;> simp [writeTape,Replay.Batch.read,h,ih]

theorem names_set (k : K) (t : Tape) (v : File K) :
    namesOf (writeTape k t v) =
      if k ∈ namesOf v then namesOf v else namesOf v ++ [k] := by
  induction v with
  | nil => simp [namesOf,writeTape]
  | cons p v ih =>
    obtain ⟨i,u⟩ := p
    by_cases h : k = i
    · subst i
      simp [namesOf,writeTape]
    · rw [writeTape,ite_eq_right h]
      change i :: namesOf (writeTape k t v) =
        if k ∈ i :: namesOf v then i :: namesOf v else (i :: namesOf v) ++ [k]
      by_cases mem : k ∈ namesOf v <;> simp [ih,h,mem]

theorem mem_set (i k : K) (t : Tape) (v : File K) :
    i ∈ namesOf (writeTape k t v) ↔ i = k ∨ i ∈ namesOf v := by
  rw [names_set]
  split
  · rename_i h
    exact ⟨Or.inr,fun e => e.elim (fun a => a.symm ▸ h) id⟩
  · simp [or_comm]

omit [DecidableEq K] in
theorem names_map (g : Span → Span) (v : File K) :
    namesOf (mapFile g v) = namesOf v := by
  simp [namesOf,mapFile,Function.comp_def]

def liftTape (g : Span → Span) (t : Tape) :=
  t.map fun p => (p.1,g p.2)

theorem read_mapFile (g : Span → Span) (k : K) (v : File K) :
    read k (mapFile g v) = liftTape g (read k v) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,t⟩ := p
    by_cases h : k = i <;> simp [mapFile,liftTape,Replay.Batch.read,h] at ih ⊢
    exact ih

theorem map_set (g : Span → Span) (k : K) (t : Tape) (v : File K) :
    mapFile g (writeTape k t v) = writeTape k (liftTape g t) (mapFile g v) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,u⟩ := p
    by_cases h : k = i <;> simp [mapFile,liftTape,writeTape,h] at ih ⊢
    exact ih

theorem Stable.set (h : Stable v) (k : K) (t : Tape) (ft : liftTape (Span.fixAt 0) t = t) :
    Stable (writeTape k t v) := by
  refine ⟨by rw [map_set,h.1,ft],?_⟩
  rw [names_set]
  split
  · exact h.2
  · rename_i missing
    refine List.nodup_append.mpr ⟨h.2, by simp, ?_⟩
    intro i hi j hj e
    have same := e.trans (List.mem_singleton.mp hj)
    exact missing (same ▸ hi)

private theorem read_missing (absent : k ∉ namesOf v) : read k v = [] := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,u⟩ := p
    simp only [namesOf,List.map_cons,List.mem_cons,not_or] at absent
    rw [Replay.Batch.read,ite_eq_right absent.1]
    exact ih absent.2

theorem ordered_ext (uniq : (namesOf v).Nodup) (order : namesOf v = namesOf w)
    (atKey : ∀ k, read k v = read k w) : v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp [namesOf] at order ⊢
  | cons p v ih =>
    obtain ⟨i,s⟩ := p
    cases w with
    | nil => simp [namesOf] at order
    | cons q w =>
      obtain ⟨j,t⟩ := q
      change i :: namesOf v = j :: namesOf w at order
      obtain ⟨key,tail⟩ := List.cons.inj order
      subst j
      have head : s = t := by simpa [Replay.Batch.read] using atKey i
      have fresh := List.nodup_cons.mp (show (i :: namesOf v).Nodup from uniq)
      have rest : v = w := by
        apply ih fresh.2 tail
        intro k
        by_cases eq : k = i
        · subst k
          rw [read_missing fresh.1,read_missing (tail ▸ fresh.1 : i ∉ namesOf w)]
        · simpa only [Replay.Batch.read,ite_eq_right eq] using atKey k
      rw [head,rest]

def difference (s t : Tape) : Tape :=
  List.zipWith (fun x y => (x.1,(⟨x.2.base,y.2.base-x.2.base⟩ : Span))) s t

omit [DecidableEq K] in
theorem names_predict (order : namesOf v = namesOf w) :
    namesOf (predict v w) = namesOf v := by
  induction v generalizing w with
  | nil => rfl
  | cons p v ih =>
    cases w with
    | nil => simp [namesOf] at order
    | cons q w =>
      change p.1 :: namesOf v = q.1 :: namesOf w at order
      exact congrArg (p.1 :: ·) (ih (List.cons.inj order).2)

theorem read_predict (order : namesOf v = namesOf w) (k : K) :
    read k (predict v w) = difference (read k v) (read k w) := by
  induction v generalizing w with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,s⟩ := p
    cases w with
    | nil => simp [namesOf] at order
    | cons q w =>
      obtain ⟨j,t⟩ := q
      change i :: namesOf v = j :: namesOf w at order
      obtain ⟨key,tail⟩ := List.cons.inj order
      subst j
      change read k ((i,difference s t) :: predict v w) = _
      by_cases h : k = i
      · simp only [Replay.Batch.read,ite_eq_left h]
      · simp only [Replay.Batch.read,ite_eq_right h,ih tail]

theorem difference_self (s : Tape) : difference s s = liftTape (Span.fixAt 0) s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨b,a⟩ := p
    change (b,(⟨a.base,a.base-a.base⟩ : Span)) :: difference s s =
      (b,a.fixAt 0) :: liftTape (Span.fixAt 0) s
    simp [Span.fixAt,Span.val,ih]

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
