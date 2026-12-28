import HasseWordPath

/-! Verify a proposed band on a separate file. The supplied span
replaces the search for a capacity. Check the word on the initial
file and require the same path throughout the entire family. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {m : ℕ} {l : L} {v w : File K} {n : Span} {pc : Option L} {ds : Path K}

abbrev Position (K L : Type) := Option L × File K

def readBand (P : Program K L) (eq : MatchPC L) (m : ℕ) (l : L)
    (v : File K) (b : Band) : Option (Position K L) :=
  if b.1.positive m then
    match compiledIssue P l m b.1 v with
    | none => none
    | some (j,t,d) =>
      if checkedPath (P l) v b.2 = some d ∧ (b.1 = Span.one ∨ back eq l j = true)
      then some (j,t) else none
  else none

private theorem guard_band (pos : n.positive m = true)
    (ok : compiledIssue P l m n v = some (pc,w,ds)) (z : ℕ) :
    checkedPath (P l) v z = some ds ↔ z = word ds := by
  have p := Span.pos pos (Nat.zero_le m)
  rw [compiledIssue_eq P l m n v p] at ok
  obtain ⟨row,start,_,steps⟩ := issue_frames (Nat.zero_le m) p (P l) ok
  have act := (steps 0 (by unfold Span.size; omega)).2
  rw [start] at act
  rw [checked_path,Actions.stamp,act]
  change (if z = word ds then some ds else none) = some ds ↔ z = word ds
  by_cases e : z = word ds
  · rw [ite_eq_left e]; exact iff_of_true rfl e
  · rw [ite_eq_right e]; exact iff_of_false (by intro h; cases h) e

private theorem accept_band (pos : n.positive m = true)
    (ok : compiledIssue P l m n v = some (pc,w,ds))
    (ret : n = Span.one ∨ back eq l pc = true) :
    readBand P eq m l v (n,word ds) = some (pc,w) := by
  rw [readBand,ite_eq_left pos,ok]
  exact ite_eq_left ⟨(guard_band pos ok _).mpr rfl,ret⟩

theorem readBand_ok {b : Band} {r : Position K L}
    (ok : readBand P eq m l v b = some r) :
    b.1.positive m = true ∧ BandOK P m l v (r.1,r.2,b) := by
  obtain ⟨a,z⟩ := b
  simp only [readBand] at ok
  split at ok
  · rename_i pos
    cases h : compiledIssue P l m a v with
    | none => rw [h] at ok; contradiction
    | some x =>
      obtain ⟨j,t,d⟩ := x
      rw [h] at ok
      dsimp only at ok
      split at ok
      · rename_i yes
        cases ok
        have same := (guard_band pos h z).mp yes.1
        subst z
        refine ⟨pos,?_⟩
        rcases yes.2 with rfl | ret
        · rw [compiledIssue_eq P l m Span.one v (by decide)] at h
          intro i le
          have p : 0 < Span.one.val i := by simp [Span.val,Span.one]
          have one := issue_frames le p (P l) h
          have sz : Span.one.size i = 1 := by simp [Span.size,Span.val,Span.one]
          rw [sz] at one
          change Follows P _ _ j (memory t i) (List.replicate (Span.one.size i) (word d))
          rw [sz]
          exact follows_one one.first
        · have looped := back_eq ret
          subst j
          apply many_ok (n := a) (eq := eq)
          rw [many,ite_eq_left pos,h]
          exact ite_eq_left ret
      · contradiction
  · contradiction

private theorem read_many {r : Chunk K L} (ok : many P eq m l v n = some r) :
    readBand P eq m l v r.2.2 = some (r.1,r.2.1) := by
  unfold many at ok
  split at ok
  · rename_i pos
    cases h : compiledIssue P l m n v with
    | none => rw [h] at ok; contradiction
    | some x =>
      obtain ⟨j,t,d⟩ := x
      rw [h] at ok
      dsimp only at ok
      split at ok
      · rename_i ret
        cases ok
        have same := back_eq ret
        subst j
        exact accept_band pos h (.inr ret)
      · contradiction
  · contradiction

/-- The receiving side uses no capacity estimate. Even run boundaries
in the returned file agree with those chosen by the producer. -/
theorem read_produced_band {r : Chunk K L} (ok : band P eq m l v = some r) :
    readBand P eq m l v r.2.2 = some (r.1,r.2.1) := by
  unfold band at ok
  cases h : compiledIssue P l m Span.one v with
  | none => rw [h] at ok; contradiction
  | some x =>
    obtain ⟨j,t,d⟩ := x
    have pos : Span.one.positive m = true := by simp [Span.positive,Span.val,Span.one]
    have one := accept_band (eq := eq) pos h (.inl rfl)
    rw [h] at ok
    dsimp only at ok
    split at ok
    · cases g : many P eq m l v (capacity v d) with
      | none => rw [g] at ok; cases ok; exact one
      | some y => rw [g] at ok; cases ok; exact read_many g
    · cases ok; exact one

end HasseCounting.Stack.Replay.Batch
