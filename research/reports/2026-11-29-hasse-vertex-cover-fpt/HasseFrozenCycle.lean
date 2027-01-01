import HasseFrozenFile
import HasseGuidedTile

/-! Transfer positivity along the checked successor equation. Agreement
of expanded tapes alone would allow zero runs. Here the checker compares
the entire file, including the keys and the run boundaries. -/
namespace HasseCounting.Stack.Replay.Batch.Frozen

variable {K L : Type} {e : K} {i m : ℕ} {v line : File K}

private theorem mapped (g : Span → Span) (fixed : Prop) (i : ℕ) (e : K) (s : File K) :
    Good fixed i e (mapFile g s) ↔
      (s.map Prod.fst).Nodup ∧ ∀ p ∈ s,
        (∀ x ∈ p.2, valid fixed i (g x.2)) ∧
          (fixed → p.1 ≠ e → apart (p.2.map Prod.fst)) := by
  simp only [Good,Runs,mapFile,List.map_map,Function.comp_def,List.forall_mem_map]

private theorem fixed_value (a : Span) (i : ℕ) : (a.fixAt i).val 0 = a.val i := by
  change a.val i + ((0 : ℕ) : ℤ) * 0 = a.val i
  rw [mul_zero,add_zero]

private theorem initial (h : Good True 0 e (mapFile (Span.fixAt 0) line)) :
    Good False 0 e line := by
  rw [mapped] at h
  refine ⟨h.1,?_⟩
  intro p hp
  refine ⟨?_,fun f => f.elim⟩
  intro x hx
  have pos := ((h.2 p hp).1 x hx).1
  rw [fixed_value] at pos
  exact ⟨pos,fun f => f.elim⟩

private theorem following (h : Good False i e (mapFile Span.next line)) :
    Good False (i+1) e line := by
  rw [mapped] at h
  refine ⟨h.1,?_⟩
  intro p hp
  refine ⟨?_,fun f => f.elim⟩
  intro x hx
  have next : x.2.next.val i = x.2.val (i+1) := by
    unfold Span.val Span.next
    push_cast
    ring
  exact ⟨by rw [← next]; exact ((h.2 p hp).1 x hx).1,fun f => f.elim⟩

private theorem finish (seed : Good True 0 e (mapFile (Span.fixAt 0) line))
    (h : Good False i e line) : Good True 0 e (mapFile (Span.fixAt i) line) := by
  rw [mapped] at seed ⊢
  refine ⟨seed.1,?_⟩
  intro p hp
  refine ⟨?_,(seed.2 p hp).2⟩
  intro x hx
  have pos := ((h.2 p hp).1 x hx).1
  exact ⟨by rw [fixed_value]; exact pos,fun _ => rfl⟩

variable [DecidableEq K] {P : Program K L} {eq : MatchPC L} {l : L}
  {r : Position K L} {bs : Row}

private theorem row_band {b : Band} (le : i ≤ m) (h : Good False i e v)
    (ok : readBand P eq m l v b = some r) : Good False i e r.2 := by
  have pos := (readBand_ok ok).1
  rw [readBand,ite_eq_left pos,compiledIssue_eq P l m b.1 v
    (Span.pos pos (Nat.zero_le m))] at ok
  cases hit : issue m b.1 (P l) v with
  | none => rw [hit] at ok; contradiction
  | some x =>
    obtain ⟨pc,w,path⟩ := x
    have step := issued (fixed := False) (n := b.1) le
      ⟨Span.pos pos le,fun f => f.elim⟩ (P l) h hit
    rw [hit] at ok
    dsimp only at ok
    split at ok
    · cases ok; exact step
    · contradiction

private theorem row_result {pc : Option L} (le : i ≤ m) (h : Good False i e v)
    (ok : bs.foldl (receive P eq m) (some (pc,v)) = some r) :
    Good False i e r.2 := by
  induction bs generalizing pc v with
  | nil => cases ok; exact h
  | cons b bs ih =>
    rw [List.foldl_cons] at ok
    obtain ⟨_,⟨j,w⟩,hit,_⟩ := receive_ok ok
    rw [hit] at ok
    cases pc with
    | none => contradiction
    | some k =>
      have step : readBand P eq m k v b = some (j,w) := hit
      exact ih (pc := j) (v := w) (row_band le h step) ok

private theorem cycle_result (h : Good True 0 e v)
    (ok : readCycle P eq l v line bs m = some r) : Good True 0 e r.2 := by
  unfold readCycle at ok
  split at ok
  · rename_i seed
    subst v
    cases run : bs.foldl (receive P eq m) (some (some l,line)) with
    | none => rw [run] at ok; contradiction
    | some pair =>
      obtain ⟨j,t⟩ := pair
      rw [run] at ok
      dsimp only at ok
      split at ok
      · rename_i hit
        cases ok
        have rows (a : ℕ) (le : a ≤ m+1) : Good False a e line := by
          induction a with
          | zero => exact initial h
          | succ a ih =>
            apply following
            rw [← hit.2]
            exact row_result (r := (j,t)) (by omega : a ≤ m) (ih (by omega)) run
        exact finish h (rows _ le_rfl)
      · contradiction
  · contradiction

private theorem family {t : Tile} {fuel : ℕ} (h : Good True 0 e v)
    (ok : readTile P eq l v t (.cycle fuel) = some r) : Good True 0 e r.2 := by
  obtain ⟨bands,n⟩ := t
  cases n with
  | zero => contradiction
  | succ m =>
    simp only [readTile] at ok
    split at ok
    · contradiction
    · exact cycle_result h ok

theorem trial_good {depth cap : ℕ} {x : File K × Tile} (h : Good True 0 e v)
    (ok : trial P eq depth l v cap = some x) : Good True 0 e x.1 :=
  family h (read_trial ok)

end HasseCounting.Stack.Replay.Batch.Frozen
