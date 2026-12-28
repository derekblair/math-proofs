import HasseGuidedStream
import HasseAffineLimit

/-! Give an exact cut to the producer, before any packet is sent.
The receiver uses acceptPacket alone. In particular it need not split
an overlong packet or expand a rejected tile. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K]

/-- The available time is n+1. The proofs are erased during execution. -/
structure BoundedOffer (P : Program K L) (eq : MatchPC L) (l : L) (v : File K) (n : ℕ) where
  step : Stride P l v n
  guide : Guide
  accepted : readTile P eq l v step.result.2.2 guide =
    some (step.result.1,step.result.2.1)

variable {P : Program K L} {eq : MatchPC L} {l : L} {v : File K} {n : ℕ}

def BoundedOffer.packet (r : BoundedOffer P eq l v n) : Packet :=
  (r.guide,r.step.result.2.2)

theorem BoundedOffer.accept (r : BoundedOffer P eq l v n) (a : Tally) :
    acceptPacket P eq (some ⟨some l,v,a⟩) r.packet = some (deposit a r.step.result) := by
  rw [BoundedOffer.packet,acceptPacket,r.accepted,Option.map_some]

private def fitOffer (n : ℕ) (g : Guide) (x : Jump K L)
    (ok : readTile P eq l v x.2.2 g = some (x.1,x.2.1)) :
    Option (BoundedOffer P eq l v n) :=
  if h : 0 < x.2.2.ticks ∧ x.2.2.ticks ≤ n+1 then
    some ⟨⟨x,(readTile_ok ok).2,h.1,h.2⟩,g,ok⟩
  else none

private def oneOffer (P : Program K L) (eq : MatchPC L) (l : L) (v : File K)
    (n : ℕ) : BoundedOffer P eq l v n := by
  have len : (single P l v).2.2.ticks = 1 := by rw [← Tile.length] <;> rfl
  refine ⟨⟨single P l v,single_ok P l v,?_,?_⟩,.literal,read_literal P eq l v⟩
  · rw [len]; exact Nat.zero_lt_one
  · rw [len]; exact Nat.succ_le_succ (Nat.zero_le _)

private def partialBand (P : Program K L) (eq : MatchPC L) (l : L) (v : File K)
    (n : ℕ) : BoundedOffer P eq l v n :=
  match h : many P eq 0 l v ⟨(n : ℤ)+1,0⟩ with
  | none => oneOffer P eq l v n
  | some x =>
    let r : Jump K L := (x.1,x.2.1,⟨[x.2.2],1⟩)
    have ok : readTile P eq l v r.2.2 .flat = some (r.1,r.2.1) := by
      rw [readTile,ite_eq_left rfl]
      exact read_many h
    match fitOffer n .flat r ok with
    | some y => y
    | none => oneOffer P eq l v n

private def partialRows (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (n cap : ℕ) : Option (BoundedOffer P eq l v n) :=
  if cap < 3 then none else
    match h : trial P eq depth l v cap with
    | none => none
    | some x => fitOffer n (.cycle depth) (some l,x.1,x.2) (read_trial h)

/-- Keep the original grouping if it fits. Otherwise propose a shorter
cycle, a horizontal band or one literal instruction, in that order. -/
def boundedOffer (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (n : ℕ) : BoundedOffer P eq l v n :=
  let x := offer P eq depth l v
  match fitOffer n x.1 x.2 (offer_read P eq depth l v) with
  | some y => y
  | none =>
    let cap := (n+1) / (x.2.2.2.ticks / x.2.2.2.count)
    match partialRows P eq depth l v n cap with
    | some y => y
    | none => partialBand P eq l v n

end HasseCounting.Stack.Replay.Batch
