import HasseFrozenTape

/-! File order is retained. A write replaces one entry or appends a
fresh key. The read and write arguments also work inside a cycle,
where the predicate concerns just one row of the affine file. -/
namespace HasseCounting.Stack.Replay.Batch.Frozen

variable {K L : Type}

def Good (fixed : Prop) (i : ℕ) (e : K) (v : File K) : Prop :=
  (v.map Prod.fst).Nodup ∧ ∀ p ∈ v, Runs fixed i (p.1 ≠ e) p.2

variable {fixed : Prop} {i m : ℕ} {e k : K} {v : File K} {t : Tape}

theorem good_cons : Good fixed i e ((k,t) :: v) ↔
    k ∉ v.map Prod.fst ∧ Runs fixed i (k ≠ e) t ∧ Good fixed i e v := by
  constructor
  · rintro ⟨keys,runs⟩
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp keys
    exact ⟨fresh,runs _ List.mem_cons_self,rest,fun p h => runs p (List.mem_cons_of_mem _ h)⟩
  · rintro ⟨fresh,ok,keys,rest⟩
    refine ⟨List.nodup_cons.mpr ⟨fresh,keys⟩,?_⟩
    intro p h
    rcases List.mem_cons.mp h with rfl | mem
    · exact ok
    · exact rest _ mem

private theorem unchanged {α : Type} (xs : List α) (f : α → α)
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  exact (List.map_congr_left (f := f) (g := id) (l := xs) h).trans (List.map_id xs)

theorem frozen (h : Good True 0 e v) : mapFile (Span.fixAt 0) v = v := by
  unfold mapFile
  apply unchanged
  rintro ⟨k,t⟩ mem
  have runs : Runs True 0 (k ≠ e) t := h.2 _ mem
  refine Prod.ext rfl ?_
  change t.map (fun x => (x.1,Span.fixAt 0 x.2)) = t
  apply unchanged
  rintro ⟨b,⟨x,y⟩⟩ hit
  have slope : y = 0 := (runs.1 _ hit).2 trivial
  simp [Span.fixAt,Span.val,slope]

variable [DecidableEq K]

theorem tape (h : Good fixed i e v) (k : K) : Runs fixed i (k ≠ e) (read k v) := by
  induction v with
  | nil => exact nil
  | cons p v ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨_,ok,rest⟩ := good_cons.mp h
    rw [read]
    split
    · rename_i same
      subst j
      exact ok
    · exact ih rest

private theorem absent {j : K} (ne : j ≠ k) (fresh : j ∉ v.map Prod.fst) :
    j ∉ (writeTape k t v).map Prod.fst := by
  induction v with
  | nil => simp [writeTape,ne]
  | cons p v ih =>
    obtain ⟨a,s⟩ := p
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    rw [writeTape]
    split
    · simp [ne,fresh.2]
    · simp [fresh.1,ih fresh.2]

theorem write (h : Good fixed i e v) (ok : Runs fixed i (k ≠ e) t) :
    Good fixed i e (writeTape k t v) := by
  induction v with
  | nil => exact good_cons.mpr ⟨by simp,ok,h⟩
  | cons p v ih =>
    obtain ⟨j,s⟩ := p
    obtain ⟨fresh,head,rest⟩ := good_cons.mp h
    rw [writeTape]
    split
    · rename_i same
      subst j
      exact good_cons.mpr ⟨fresh,ok,rest⟩
    · rename_i ne
      exact good_cons.mpr ⟨absent (Ne.symm ne) fresh,head,ih rest⟩

private theorem prepended {n : Span} {d : Fin 5} {x : Option (Exit K L)} {r : Exit K L}
    (ok : prepend n k d x = some r) : ∃ y, x = some y ∧ y.2.1 = r.2.1 := by
  cases x with
  | none => contradiction
  | some y =>
    obtain ⟨pc,w,path⟩ := y
    rw [prepend] at ok
    split at ok
    · cases ok; exact ⟨_,rfl,rfl⟩
    · contradiction

theorem issued {n : Span} {r : Exit K L} (le : i ≤ m) (hn : valid fixed i n)
    (c : Code K L) (h : Good fixed i e v) (ok : issue m n c v = some r) :
    Good fixed i e r.2.1 := by
  induction c generalizing v r with
  | jump | halt => cases ok; exact h
  | put k b q ih =>
    rw [issue] at ok
    obtain ⟨y,step,out⟩ := prepended ok
    rw [← out]
    exact @ih _ _ (write h (pushed hn (tape h k) m b)) step
  | take k f ih =>
    rw [issue] at ok
    cases hit : pull m n (read k v) with
    | none => rw [hit] at ok; contradiction
    | some pair =>
      obtain ⟨o,t⟩ := pair
      rw [hit] at ok
      obtain ⟨y,step,out⟩ := prepended ok
      rw [← out]
      exact @ih o _ _ (write h (pulled hn le (tape h k) hit)) step

private theorem literal_good (c : Code K L) (h : Good True 0 e v) :
    Good True 0 e (literal c v).2.1 := by
  induction c generalizing v with
  | jump | halt => exact h
  | put k b q ih =>
    have one : valid True 0 Span.one := ⟨by decide,fun _ => rfl⟩
    exact @ih _ (write h (pushed one (tape h k) 0 b))
  | take k f ih =>
    exact @ih (popOne (read k v)).1 _ (write h (popped (tape h k)))

theorem single_good (P : Program K L) (l : L) (h : Good True 0 e v) :
    Good True 0 e (single P l v).2.1 := by
  rw [single,compiledLiteral_eq]
  exact literal_good _ h

end HasseCounting.Stack.Replay.Batch.Frozen
