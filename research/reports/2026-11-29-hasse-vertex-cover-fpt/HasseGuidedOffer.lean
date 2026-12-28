import HasseGuidedTile

/-! Retain the branch chosen by the existing producer. Erasing the tag
gives precisely advance, including its original progress check. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] (P : Program K L) (eq : MatchPC L)
  (depth : ℕ) (l : L) (v : File K)

abbrev Offer (K L : Type) := Guide × Jump K L

private def tagged : Option (Offer K L) :=
  match band P eq 0 l v with
  | none => none
  | some (j,t,b) =>
    let first : Offer K L := (.flat,j,t,⟨[b],1⟩)
    if b.1.base = 1 ∧ (b.2 = 6 ∨ b.2 = 7 ∨ b.2 = 39) ∧
        32 < allowance (P l) v ∧ eq.same l l = true then
      match trial P eq (rowDepth depth b.2) l v (allowance (P l) v) with
      | some (w,x) => some (.cycle (rowDepth depth b.2),some l,w,x)
      | none => some first
    else some first

private theorem tagged_eq :
    (tagged P eq depth l v).map Prod.snd = jump P eq depth l v := by
  unfold tagged jump
  cases band P eq 0 l v with
  | none => rfl
  | some p =>
    obtain ⟨j,t,b⟩ := p
    dsimp only
    by_cases gate : b.1.base = 1 ∧ (b.2 = 6 ∨ b.2 = 7 ∨ b.2 = 39) ∧
        32 < allowance (P l) v ∧ eq.same l l = true
    · simp only [ite_eq_left gate]
      cases trial P eq (rowDepth depth b.2) l v (allowance (P l) v) with
      | none => rfl
      | some y => obtain ⟨w,x⟩ := y; rfl
    · simp only [ite_eq_right gate,Option.map_some]

private theorem tagged_ok {y : Offer K L} (ok : tagged P eq depth l v = some y) :
    readTile P eq l v y.2.2.2 y.1 = some (y.2.1,y.2.2.1) := by
  unfold tagged at ok
  cases h : band P eq 0 l v with
  | none => rw [h] at ok; contradiction
  | some p =>
    obtain ⟨j,t,b⟩ := p
    rw [h] at ok
    dsimp only at ok
    split at ok
    · cases a : trial P eq (rowDepth depth b.2) l v (allowance (P l) v) with
      | none => rw [a] at ok; cases ok; exact read_flat h
      | some x =>
        obtain ⟨w,z⟩ := x
        rw [a] at ok
        cases ok
        exact read_trial a
    · cases ok; exact read_flat h

def offer : Offer K L :=
  match tagged P eq depth l v with
  | some (g,r) =>
    if 0 < r.2.2.count ∧ 0 < (r.2.2.runs.head?.map (fun b => b.1.size 0)).getD 0
    then (g,r) else (.literal,single P l v)
  | none => (.literal,single P l v)

theorem offer_eq : (offer P eq depth l v).2 = advance P eq depth l v := by
  rw [offer,advance,← tagged_eq]
  cases tagged P eq depth l v with
  | none => rfl
  | some y =>
    obtain ⟨g,r⟩ := y
    simp only [Option.map_some]
    by_cases good : 0 < r.2.2.count ∧
        0 < (r.2.2.runs.head?.map (fun b => b.1.size 0)).getD 0
    · simp only [ite_eq_left good]
    · simp only [ite_eq_right good]

theorem offer_read :
    let y := offer P eq depth l v
    readTile P eq l v y.2.2.2 y.1 = some (y.2.1,y.2.2.1) := by
  dsimp only
  unfold offer
  cases h : tagged P eq depth l v with
  | none => exact read_literal P eq l v
  | some y =>
    obtain ⟨g,r⟩ := y
    dsimp only
    split
    · exact tagged_ok P eq depth l v h
    · exact read_literal P eq l v

/-- Neither area nor the run counter needs its expansion fallback
on a tile emitted by the original advance function. -/
theorem advance_solid : (advance P eq depth l v).2.2.Solid := by
  rw [← offer_eq]
  exact (readTile_ok (offer_read P eq depth l v)).1

end HasseCounting.Stack.Replay.Batch
